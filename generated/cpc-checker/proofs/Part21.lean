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

theorem case_0_eo__24eo_5fprog_5fbool_2deq_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2deq_2dtrue s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_eq_true.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_eq_true.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2deq_2dtrue
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a0 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bool_eq_true.case_0 using hn_a0

/-- logos's `__eo_prog_bool_eq_true` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2deq_2dtrue.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_eq_true x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_eq_true.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_eq_true
  unfold EoCases.__eo_prog_bool_eq_true.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2deq_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2deq_2dtrue s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_eq_true x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2deq_2dtrue.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2deq_2dtrue
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2deq_2dtrue_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_eq_true.case_0

theorem eo__24eo_5fprog_5fbool_2deq_2dtrue_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2deq_2dtrue.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2deq_2dtrue
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2deq_2dtrue s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_eq_true x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2deq_2dtrue_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimpl_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimpl_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_impl_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_impl_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimpl_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3d_3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_or.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_not.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v4 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v8 dropping h_a1 h_v9 hinv10 s10 v9
  store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 h_v8 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v10 v11 _ _ hinv12 h64 h_v10 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v4 h_v8 dropping h_v10 h_v11 hinv12 s12 v10 v11
  store_step with Store.apply_rep s13 v8 v12 _ _ hinv13 h64 h_v8 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 dropping h_v12 h_v8 hinv13 s13 v12 v8
  store_step with Store.apply_rep s14 v4 v13 _ _ hinv14 h64 h_v4 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v13 h_v4 hinv14 s14 v13 v4
  case_done hinv15 hG with h_v14 in EoCases.__eo_prog_bool_impl_elim.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_impl_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimpl_2delim.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_impl_elim x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_impl_elim.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_impl_elim
  unfold EoCases.__eo_prog_bool_impl_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimpl_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dimpl_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_impl_elim x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimpl_2delim.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dimpl_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimpl_2delim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_impl_elim.case_0

theorem eo__24eo_5fprog_5fbool_2dimpl_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimpl_2delim.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dimpl_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimpl_2delim s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_impl_elim x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimpl_2delim_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_impl_false1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_impl_false1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__3d_3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_not.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv8 s8 v5 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bool_impl_false1.case_0 using hn_a0

/-- logos's `__eo_prog_bool_impl_false1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimpl_2dfalse1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_impl_false1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_impl_false1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_impl_false1
  unfold EoCases.__eo_prog_bool_impl_false1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_impl_false1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimpl_2dfalse1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_impl_false1.case_0

theorem eo__24eo_5fprog_5fbool_2dimpl_2dfalse1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimpl_2dfalse1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dimpl_2dfalse1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_impl_false1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_impl_false2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_impl_false2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__3d_3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v2 hinv3 s3 v1 v2
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_a0 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv7 s7 v5 v6
  case_done hinv8 hG with h_v7 in EoCases.__eo_prog_bool_impl_false2.case_0 using hn_a0

/-- logos's `__eo_prog_bool_impl_false2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimpl_2dfalse2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_impl_false2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_impl_false2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_impl_false2
  unfold EoCases.__eo_prog_bool_impl_false2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_impl_false2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimpl_2dfalse2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_impl_false2.case_0

theorem eo__24eo_5fprog_5fbool_2dimpl_2dfalse2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimpl_2dfalse2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dimpl_2dfalse2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_impl_false2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimpl_2dfalse2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_impl_true1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_impl_true1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__3d_3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv7 s7 v5 v6
  case_done hinv8 hG with h_v7 in EoCases.__eo_prog_bool_impl_true1.case_0 using hn_a0

/-- logos's `__eo_prog_bool_impl_true1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimpl_2dtrue1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_impl_true1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_impl_true1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_impl_true1
  unfold EoCases.__eo_prog_bool_impl_true1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_impl_true1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimpl_2dtrue1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_impl_true1.case_0

theorem eo__24eo_5fprog_5fbool_2dimpl_2dtrue1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimpl_2dtrue1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dimpl_2dtrue1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_impl_true1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_impl_true2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_impl_true2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__3d_3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v2 hinv3 s3 v1 v2
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a0 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bool_impl_true2.case_0 using hn_a0

/-- logos's `__eo_prog_bool_impl_true2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimpl_2dtrue2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_impl_true2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_impl_true2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_impl_true2
  unfold EoCases.__eo_prog_bool_impl_true2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_impl_true2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimpl_2dtrue2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_impl_true2.case_0

theorem eo__24eo_5fprog_5fbool_2dimpl_2dtrue2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimpl_2dtrue2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dimpl_2dtrue2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_impl_true2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimpl_2dtrue2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_implies_de_morgan.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_implies_de_morgan.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d_3e.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with CtorSpec.eo_and.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v6 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with CtorSpec.eo_and.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v6 h_v8 dropping hinv9 s9
  store_step with CtorSpec.eo_not.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_v6 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v6 h_v8 h_v9 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v9 v11 _ _ hinv12 h64 h_v9 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v6 h_v8 dropping h_v11 h_v9 hinv12 s12 v11 v9
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v6 h_v8 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v12 v13 _ _ hinv14 h64 h_v12 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v6 h_v8 dropping h_v12 h_v13 hinv14 s14 v12 v13
  store_step with Store.apply_rep s15 v8 v14 _ _ hinv15 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v6 dropping h_v14 h_v8 hinv15 s15 v14 v8
  store_step with Store.apply_rep s16 v6 v15 _ _ hinv16 h64 h_v6 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v6 hinv16 s16 v15 v6
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bool_implies_de_morgan.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_implies_de_morgan` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_implies_de_morgan x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_implies_de_morgan.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_implies_de_morgan
  unfold EoCases.__eo_prog_bool_implies_de_morgan.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_implies_de_morgan x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_implies_de_morgan.case_0

theorem eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_implies_de_morgan x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_implies_or_distrib.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_implies_or_distrib.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo__3d_3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_or.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with Store.apply_rep s9 v8 a3 _ _ hinv9 h64 h_v8 h_a3 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v0 v9 _ _ hinv10 h64 h_v0 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v9 hinv10 s10 v0 v9
  store_step with CtorSpec.eo_and.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo__3d_3e.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v12 a0 _ _ hinv13 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 h_v11 dropping h_a0 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v13 a3 _ _ hinv14 h64 h_v13 h_a3 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 h_v11 dropping h_v13 hinv14 s14 v13
  store_step with Store.apply_rep s15 v11 v14 _ _ hinv15 h64 h_v11 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 dropping h_v11 h_v14 hinv15 s15 v11 v14
  store_step with CtorSpec.eo_and.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo__3d_3e.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 h_v15 h_v16 dropping hinv17 s17
  store_step with CtorSpec.eo_or.constant s18 hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 h_v15 h_v16 h_v17 dropping hinv18 s18
  store_step with CtorSpec.eo_or.constant s19 hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a1 h_a2 h_a3 h_v10 h_v15 h_v16 h_v17 h_v18 dropping hinv19 s19
  store_step with Store.apply_rep s20 v19 a1 _ _ hinv20 h64 h_v19 h_a1 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 h_v17 h_v18 dropping h_a1 h_v19 hinv20 s20 v19
  store_step with Store.apply_rep s21 v20 a2 _ _ hinv21 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a3 h_v10 h_v15 h_v16 h_v17 h_v18 dropping h_a2 h_v20 hinv21 s21 v20
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s22 e_v22 (by rw [he_v22]; rfl) h_v18 h_v21 hinv22 h64 (hG.rem hrem) op_not_left_eo_or op_nil_apply_eo_or as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a3 h_v10 h_v15 h_v16 h_v17 dropping h_v18 h_v21 he_v22 hinv22 e_v22 s22 v18 v21
  store_step with Store.apply_mk_rep s23 v17 v22 _ _ hinv23 h64 h_v17 h_v22 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a3 h_v10 h_v15 h_v16 dropping h_v17 h_v22 hinv23 s23 v17 v22
  store_step with Store.apply_mk_rep s24 v23 a3 _ _ hinv24 h64 h_v23 h_a3 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v10 h_v15 h_v16 dropping h_a3 h_v23 hinv24 s24 v23
  store_step with Store.apply_mk_rep s25 v16 v24 _ _ hinv25 h64 h_v16 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v10 h_v15 dropping h_v16 h_v24 hinv25 s25 v16 v24
  store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_v10 h_v15 h_v25 dropping hinv26 s26
  store_step with Store.apply_mk_rep s27 v25 v26 _ _ hinv27 h64 h_v25 h_v26 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_v10 h_v15 dropping h_v25 h_v26 hinv27 s27 v25 v26
  store_step with Store.apply_mk_rep s28 v15 v27 _ _ hinv28 h64 h_v15 h_v27 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_v10 dropping h_v15 h_v27 hinv28 s28 v15 v27
  store_step with Store.apply_mk_rep s29 v10 v28 _ _ hinv29 h64 h_v10 h_v28 as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying dropping h_v10 h_v28 hinv29 s29 v10 v28
  case_done hinv30 hG with h_v29 in EoCases.__eo_prog_bool_implies_or_distrib.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bool_implies_or_distrib` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bool_implies_or_distrib x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_implies_or_distrib.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_implies_or_distrib
  unfold EoCases.__eo_prog_bool_implies_or_distrib.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_implies_or_distrib x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bool_implies_or_distrib.case_0

theorem eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bool_implies_or_distrib x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_not_eq_elim1.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_not_eq_elim1.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v6 dropping hinv7 s7
  store_step with CtorSpec.eo_not.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v6 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v6 h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v7 v9 _ _ hinv10 h64 h_v7 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_v6 dropping h_v7 h_v9 hinv10 s10 v7 v9
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v6 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v6 v11 _ _ hinv12 h64 h_v6 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v6 hinv12 s12 v11 v6
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_bool_not_eq_elim1.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_not_eq_elim1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_not_eq_elim1 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_not_eq_elim1.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_not_eq_elim1
  unfold EoCases.__eo_prog_bool_not_eq_elim1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_not_eq_elim1 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_not_eq_elim1.case_0

theorem eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_not_eq_elim1 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_not_eq_elim2.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_not_eq_elim2.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v6 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with CtorSpec.eo_not.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v6 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v6 h_v8 dropping h_a1 h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v8 v10 _ _ hinv11 h64 h_v8 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v6 dropping h_v10 h_v8 hinv11 s11 v10 v8
  store_step with Store.apply_rep s12 v6 v11 _ _ hinv12 h64 h_v6 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v6 hinv12 s12 v11 v6
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_bool_not_eq_elim2.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_not_eq_elim2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_not_eq_elim2 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_not_eq_elim2.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_not_eq_elim2
  unfold EoCases.__eo_prog_bool_not_eq_elim2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_not_eq_elim2 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_not_eq_elim2.case_0

theorem eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_not_eq_elim2 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dnot_2dfalse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dnot_2dfalse s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_not_false.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_not_false.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dnot_2dfalse
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bool_not_false.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bool_not_false.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bool_not_false.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_v4 h_v6 h_v7 dropping h_a1 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bool_not_false.case_0
  pat_same v7 a0 with h_v7 h_a0 using hinv1 else hinv1 hG in EoCases.__eo_prog_bool_not_false.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_a0 h_v4 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v4 v9 with h_v4 h_v9 using hinv2 else hinv2 hG in EoCases.__eo_prog_bool_not_false.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a0 dropping h_v4 h_v9 hinv2 s2 v4 v9
  store_step with CtorSpec.eo_not.constant s3 hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a0 h_v10 dropping hinv3 s3
  store_step with Store.apply_rep s4 v11 a0 _ _ hinv4 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v10 dropping h_a0 h_v11 hinv4 s4 v11
  store_step with Store.apply_rep s5 v10 v12 _ _ hinv5 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying dropping h_v10 h_v12 hinv5 s5 v10 v12
  store_step with Store.literal_boolean_spec s6 false hinv6 h64 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_v13 dropping hinv6 s6
  store_step with Store.apply_rep s7 v13 v14 _ _ hinv7 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv7 s7 v13 v14
  case_done hinv8 hG with h_v15 in EoCases.__eo_prog_bool_not_false.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7

/-- logos's `__eo_prog_bool_not_false` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dnot_2dfalse.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_not_false x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_not_false.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_not_false
  unfold EoCases.__eo_prog_bool_not_false.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dnot_2dfalse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dnot_2dfalse s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_not_false x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dnot_2dfalse.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dnot_2dfalse
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dnot_2dfalse_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_not_false.case_0

theorem eo__24eo_5fprog_5fbool_2dnot_2dfalse_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dnot_2dfalse.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dnot_2dfalse
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dnot_2dfalse s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_not_false x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dnot_2dfalse_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_not_ite_elim.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_not_ite_elim.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_ite.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a2 _ _ hinv5 h64 h_v4 h_a2 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v1 v5 _ _ hinv6 h64 h_v1 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v5 hinv6 s6 v1 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with CtorSpec.eo_ite.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_a2 h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with CtorSpec.eo_not.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_a2 h_v7 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a2 h_v7 h_v9 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v9 v11 _ _ hinv12 h64 h_v9 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a2 h_v7 dropping h_v11 h_v9 hinv12 s12 v11 v9
  store_step with CtorSpec.eo_not.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a2 h_v7 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v13 a2 _ _ hinv14 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v7 h_v12 dropping h_a2 h_v13 hinv14 s14 v13
  store_step with Store.apply_rep s15 v12 v14 _ _ hinv15 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v7 dropping h_v12 h_v14 hinv15 s15 v12 v14
  store_step with Store.apply_rep s16 v7 v15 _ _ hinv16 h64 h_v7 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v7 hinv16 s16 v15 v7
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bool_not_ite_elim.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bool_not_ite_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dnot_2dite_2delim.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bool_not_ite_elim x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_not_ite_elim.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_not_ite_elim
  unfold EoCases.__eo_prog_bool_not_ite_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_not_ite_elim x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dnot_2dite_2delim.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bool_not_ite_elim.case_0

theorem eo__24eo_5fprog_5fbool_2dnot_2dite_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dnot_2dite_2delim.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbool_2dnot_2dite_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bool_not_ite_elim x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dnot_2dite_2delim_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dnot_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dnot_2dtrue s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_not_true.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_not_true.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dnot_2dtrue
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bool_not_true.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bool_not_true.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bool_not_true.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_v4 h_v6 h_v7 dropping h_a1 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bool_not_true.case_0
  pat_same v7 a0 with h_v7 h_a0 using hinv1 else hinv1 hG in EoCases.__eo_prog_bool_not_true.case_0
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_a0 h_v4 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v4 v9 with h_v4 h_v9 using hinv2 else hinv2 hG in EoCases.__eo_prog_bool_not_true.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a0 dropping h_v4 h_v9 hinv2 s2 v4 v9
  store_step with CtorSpec.eo_not.constant s3 hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a0 h_v10 dropping hinv3 s3
  store_step with Store.apply_rep s4 v11 a0 _ _ hinv4 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v10 dropping h_a0 h_v11 hinv4 s4 v11
  store_step with Store.apply_rep s5 v10 v12 _ _ hinv5 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying dropping h_v10 h_v12 hinv5 s5 v10 v12
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_v13 dropping hinv6 s6
  store_step with Store.apply_rep s7 v13 v14 _ _ hinv7 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv7 s7 v13 v14
  case_done hinv8 hG with h_v15 in EoCases.__eo_prog_bool_not_true.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7

/-- logos's `__eo_prog_bool_not_true` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dnot_2dtrue.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_not_true x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_not_true.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_not_true
  unfold EoCases.__eo_prog_bool_not_true.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dnot_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dnot_2dtrue s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_not_true x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dnot_2dtrue.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dnot_2dtrue
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dnot_2dtrue_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_not_true.case_0

theorem eo__24eo_5fprog_5fbool_2dnot_2dtrue_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dnot_2dtrue.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dnot_2dtrue
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dnot_2dtrue s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_not_true x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dnot_2dtrue_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_not_xor_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_not_xor_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_xor.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v6 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v6 dropping h_a1 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v6 v9 _ _ hinv10 h64 h_v6 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v6 h_v9 hinv10 s10 v6 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_bool_not_xor_elim.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_not_xor_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_not_xor_elim x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_not_xor_elim.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_not_xor_elim
  unfold EoCases.__eo_prog_bool_not_xor_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_not_xor_elim x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_not_xor_elim.case_0

theorem eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_not_xor_elim x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_or_and_distrib.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_or_and_distrib.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_and.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_and.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a3 _ _ hinv10 h64 h_v9 h_a3 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v8 dropping h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v10 a4 _ _ hinv11 h64 h_v10 h_a4 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v8 dropping h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v8 v11 _ _ hinv12 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 dropping h_v11 h_v8 hinv12 s12 v11 v8
  store_step with Store.apply_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_or.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v15 a0 _ _ hinv16 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping h_a0 h_v15 hinv16 s16 v15
  store_step with CtorSpec.eo_or.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a3 _ _ hinv18 h64 h_v17 h_a3 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v16 dropping h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v18 a4 _ _ hinv19 h64 h_v18 h_a4 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v16 dropping h_v18 hinv19 s19 v18
  store_step with Store.apply_rep s20 v16 v19 _ _ hinv20 h64 h_v16 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping h_v16 h_v19 hinv20 s20 v16 v19
  store_step with Store.apply_rep s21 v14 v20 _ _ hinv21 h64 h_v14 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 dropping h_v14 h_v20 hinv21 s21 v14 v20
  store_step with CtorSpec.eo_and.constant s22 hinv22 h64 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v21 dropping hinv22 s22
  store_step with CtorSpec.eo_or.constant s23 hinv23 h64 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v21 h_v22 dropping hinv23 s23
  store_step with CtorSpec.eo_and.constant s24 hinv24 h64 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v21 h_v22 h_v23 dropping hinv24 s24
  store_step with CtorSpec.eo_and.constant s25 hinv25 h64 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v13 h_v21 h_v22 h_v23 h_v24 dropping hinv25 s25
  store_step with Store.apply_rep s26 v25 a1 _ _ hinv26 h64 h_v25 h_a1 (by ns_tac) (by ns_tac) as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_a2 h_a3 h_a4 h_v13 h_v21 h_v22 h_v23 h_v24 dropping h_a1 h_v25 hinv26 s26 v25
  store_step with Store.apply_rep s27 v26 a2 _ _ hinv27 h64 h_v26 h_a2 (by ns_tac) (by ns_tac) as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_a3 h_a4 h_v13 h_v21 h_v22 h_v23 h_v24 dropping h_a2 h_v26 hinv27 s27 v26
  step as ⟨e_v28, he_v28⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s28 e_v28 (by rw [he_v28]; rfl) h_v24 h_v27 hinv28 h64 (hG.rem hrem) op_not_left_eo_and op_nil_apply_eo_and as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_a3 h_a4 h_v13 h_v21 h_v22 h_v23 dropping h_v24 h_v27 he_v28 hinv28 e_v28 s28 v24 v27
  store_step with Store.apply_mk_rep s29 v23 v28 _ _ hinv29 h64 h_v23 h_v28 as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying h_a3 h_a4 h_v13 h_v21 h_v22 dropping h_v23 h_v28 hinv29 s29 v23 v28
  store_step with CtorSpec.eo_or.constant s30 hinv30 h64 as ⟨v30, s31, hinv31, h_v30⟩ growing hG carrying h_a3 h_a4 h_v13 h_v21 h_v22 h_v29 dropping hinv30 s30
  store_step with Store.apply_rep s31 v30 a3 _ _ hinv31 h64 h_v30 h_a3 (by ns_tac) (by ns_tac) as ⟨v31, s32, hinv32, h_v31⟩ growing hG carrying h_a4 h_v13 h_v21 h_v22 h_v29 dropping h_a3 h_v30 hinv31 s31 v30
  store_step with Store.apply_rep s32 v31 a4 _ _ hinv32 h64 h_v31 h_a4 (by ns_tac) (by ns_tac) as ⟨v32, s33, hinv33, h_v32⟩ growing hG carrying h_v13 h_v21 h_v22 h_v29 dropping h_a4 h_v31 hinv32 s32 v31
  store_step with Store.apply_mk_rep s33 v29 v32 _ _ hinv33 h64 h_v29 h_v32 as ⟨v33, s34, hinv34, h_v33⟩ growing hG carrying h_v13 h_v21 h_v22 dropping h_v29 h_v32 hinv33 s33 v29 v32
  store_step with Store.apply_mk_rep s34 v22 v33 _ _ hinv34 h64 h_v22 h_v33 as ⟨v34, s35, hinv35, h_v34⟩ growing hG carrying h_v13 h_v21 dropping h_v22 h_v33 hinv34 s34 v22 v33
  store_step with Store.literal_boolean_spec s35 true hinv35 h64 as ⟨v35, s36, hinv36, h_v35⟩ growing hG carrying h_v13 h_v21 h_v34 dropping hinv35 s35
  store_step with Store.apply_mk_rep s36 v34 v35 _ _ hinv36 h64 h_v34 h_v35 as ⟨v36, s37, hinv37, h_v36⟩ growing hG carrying h_v13 h_v21 dropping h_v34 h_v35 hinv36 s36 v34 v35
  store_step with Store.apply_mk_rep s37 v21 v36 _ _ hinv37 h64 h_v21 h_v36 as ⟨v37, s38, hinv38, h_v37⟩ growing hG carrying h_v13 dropping h_v21 h_v36 hinv37 s37 v21 v36
  store_step with Store.apply_mk_rep s38 v13 v37 _ _ hinv38 h64 h_v13 h_v37 as ⟨v38, s39, hinv39, h_v38⟩ growing hG carrying dropping h_v13 h_v37 hinv38 s38 v13 v37
  case_done hinv39 hG with h_v38 in EoCases.__eo_prog_bool_or_and_distrib.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bool_or_and_distrib` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bool_or_and_distrib x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_or_and_distrib.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_or_and_distrib
  unfold EoCases.__eo_prog_bool_or_and_distrib.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_or_and_distrib x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bool_or_and_distrib.case_0

theorem eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bool_or_and_distrib x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_or_de_morgan.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_or_de_morgan.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_or.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_and.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_not.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v10 v12 _ _ hinv13 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_v9 dropping h_v10 h_v12 hinv13 s13 v10 v12
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_not.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_or.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_or.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a1 _ _ hinv18 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a1 h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v18 a2 _ _ hinv19 h64 h_v18 h_a2 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a2 h_v18 hinv19 s19 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v20 (by rw [he_v20]; rfl) h_v16 h_v19 hinv20 h64 (hG.rem hrem) op_not_left_eo_or op_nil_apply_eo_or as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 dropping h_v16 h_v19 he_v20 hinv20 e_v20 s20 v16 v19
  store_step with Store.apply_mk_rep s21 v15 v20 _ _ hinv21 h64 h_v15 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v9 h_v13 h_v14 dropping h_v15 h_v20 hinv21 s21 v15 v20
  store_step with Store.apply_mk_rep s22 v14 v21 _ _ hinv22 h64 h_v14 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v9 h_v13 dropping h_v14 h_v21 hinv22 s22 v14 v21
  store_step with Store.literal_boolean_spec s23 true hinv23 h64 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v9 h_v13 h_v22 dropping hinv23 s23
  store_step with Store.apply_mk_rep s24 v22 v23 _ _ hinv24 h64 h_v22 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v9 h_v13 dropping h_v22 h_v23 hinv24 s24 v22 v23
  store_step with Store.apply_mk_rep s25 v13 v24 _ _ hinv25 h64 h_v13 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v9 dropping h_v13 h_v24 hinv25 s25 v13 v24
  store_step with Store.apply_mk_rep s26 v9 v25 _ _ hinv26 h64 h_v9 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying dropping h_v25 h_v9 hinv26 s26 v25 v9
  case_done hinv27 hG with h_v26 in EoCases.__eo_prog_bool_or_de_morgan.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bool_or_de_morgan` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bool_or_de_morgan x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_or_de_morgan.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_or_de_morgan
  unfold EoCases.__eo_prog_bool_or_de_morgan.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_or_de_morgan x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bool_or_de_morgan.case_0

theorem eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bool_or_de_morgan x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_or_taut.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_or_taut.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_or.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_or.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_not.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a1 _ _ hinv7 h64 h_v6 h_a1 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 h_v5 dropping h_a1 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with Store.apply_rep s9 v8 a3 _ _ hinv9 h64 h_v8 h_a3 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a2 h_v0 h_v1 h_v3 h_v4 dropping h_a3 h_v8 hinv9 s9 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s10 e_v10 (by rw [he_v10]; rfl) h_v4 h_a2 h_v9 hinv10 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping h_a2 h_v4 h_v9 he_v10 hinv10 e_v10 s10 v4 v9
  store_step with Store.apply_mk_rep s11 v3 v10 _ _ hinv11 h64 h_v3 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v10 h_v3 hinv11 s11 v10 v3
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v12 (by rw [he_v12]; rfl) h_v1 h_a0 h_v11 hinv12 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v0 dropping h_a0 h_v1 h_v11 he_v12 hinv12 e_v12 s12 v1 v11
  store_step with Store.apply_mk_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with Store.literal_boolean_spec s14 true hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v13 dropping hinv14 s14
  store_step with Store.apply_mk_rep s15 v13 v14 _ _ hinv15 h64 h_v13 h_v14 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv15 s15 v13 v14
  case_done hinv16 hG with h_v15 in EoCases.__eo_prog_bool_or_taut.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bool_or_taut` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dor_2dtaut.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bool_or_taut x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_or_taut.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_or_taut
  unfold EoCases.__eo_prog_bool_or_taut.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dor_2dtaut_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbool_2dor_2dtaut s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_or_taut x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dor_2dtaut.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbool_2dor_2dtaut
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bool_or_taut.case_0

theorem eo__24eo_5fprog_5fbool_2dor_2dtaut_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dor_2dtaut.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbool_2dor_2dtaut
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dor_2dtaut s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bool_or_taut x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dor_2dtaut_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_or_taut2.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_or_taut2.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_not.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v2 v4 _ _ hinv5 h64 h_v2 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 h_v4 hinv5 s5 v2 v4
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v5 dropping hinv6 s6
  store_step with CtorSpec.eo_or.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v5 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a2 h_a3 h_v0 h_v1 h_v5 h_v6 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v8 a3 _ _ hinv9 h64 h_v8 h_a3 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a2 h_v0 h_v1 h_v5 h_v6 dropping h_a3 h_v8 hinv9 s9 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s10 e_v10 (by rw [he_v10]; rfl) h_v6 h_a2 h_v9 hinv10 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v0 h_v1 h_v5 dropping h_a2 h_v6 h_v9 he_v10 hinv10 e_v10 s10 v6 v9
  store_step with Store.apply_mk_rep s11 v5 v10 _ _ hinv11 h64 h_v5 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v10 h_v5 hinv11 s11 v10 v5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v12 (by rw [he_v12]; rfl) h_v1 h_a0 h_v11 hinv12 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v0 dropping h_a0 h_v1 h_v11 he_v12 hinv12 e_v12 s12 v1 v11
  store_step with Store.apply_mk_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with Store.literal_boolean_spec s14 true hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v13 dropping hinv14 s14
  store_step with Store.apply_mk_rep s15 v13 v14 _ _ hinv15 h64 h_v13 h_v14 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv15 s15 v13 v14
  case_done hinv16 hG with h_v15 in EoCases.__eo_prog_bool_or_taut2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bool_or_taut2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dor_2dtaut2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bool_or_taut2 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_or_taut2.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_or_taut2
  unfold EoCases.__eo_prog_bool_or_taut2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dor_2dtaut2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbool_2dor_2dtaut2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_or_taut2 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dor_2dtaut2.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbool_2dor_2dtaut2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dor_2dtaut2_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bool_or_taut2.case_0

theorem eo__24eo_5fprog_5fbool_2dor_2dtaut2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dor_2dtaut2.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbool_2dor_2dtaut2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dor_2dtaut2 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bool_or_taut2 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dor_2dtaut2_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dxor_2dcomm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dxor_2dcomm s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_xor_comm.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_xor_comm.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dxor_2dcomm
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_xor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_xor.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v4 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v4 h_v7 hinv8 s8 v4 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bool_xor_comm.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_xor_comm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dxor_2dcomm.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_xor_comm x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_xor_comm.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_xor_comm
  unfold EoCases.__eo_prog_bool_xor_comm.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dxor_2dcomm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dxor_2dcomm s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_xor_comm x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dxor_2dcomm.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dxor_2dcomm
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dxor_2dcomm_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_xor_comm.case_0

theorem eo__24eo_5fprog_5fbool_2dxor_2dcomm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dxor_2dcomm.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dxor_2dcomm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dxor_2dcomm s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_xor_comm x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dxor_2dcomm_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dxor_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dxor_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_xor_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_xor_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dxor_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_xor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_not.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with Store.apply_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_a1 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v4 v9 _ _ hinv10 h64 h_v4 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v4 h_v9 hinv10 s10 v4 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_bool_xor_elim.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bool_xor_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dxor_2delim.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bool_xor_elim x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_xor_elim.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_xor_elim
  unfold EoCases.__eo_prog_bool_xor_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dxor_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbool_2dxor_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_xor_elim x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dxor_2delim.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbool_2dxor_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dxor_2delim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bool_xor_elim.case_0

theorem eo__24eo_5fprog_5fbool_2dxor_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dxor_2delim.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbool_2dxor_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dxor_2delim s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bool_xor_elim x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dxor_2delim_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dxor_2dfalse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dxor_2dfalse s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_xor_false.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_xor_false.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dxor_2dfalse
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_xor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a0 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bool_xor_false.case_0 using hn_a0

/-- logos's `__eo_prog_bool_xor_false` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dxor_2dfalse.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_xor_false x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_xor_false.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_xor_false
  unfold EoCases.__eo_prog_bool_xor_false.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dxor_2dfalse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dxor_2dfalse s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_xor_false x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dxor_2dfalse.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dxor_2dfalse
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dxor_2dfalse_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_xor_false.case_0

theorem eo__24eo_5fprog_5fbool_2dxor_2dfalse_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dxor_2dfalse.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dxor_2dfalse
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dxor_2dfalse s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_xor_false x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dxor_2dfalse_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dxor_2dnrefl_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dxor_2dnrefl s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_xor_nrefl.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_xor_nrefl.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dxor_2dnrefl
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_xor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_not.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 h_v2 dropping h_a0 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v2 v4 _ _ hinv5 h64 h_v2 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v0 dropping h_v2 h_v4 hinv5 s5 v2 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v6 v7 _ _ hinv8 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v6 h_v7 hinv8 s8 v6 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bool_xor_nrefl.case_0 using hn_a0

/-- logos's `__eo_prog_bool_xor_nrefl` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dxor_2dnrefl.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_xor_nrefl x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_xor_nrefl.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_xor_nrefl
  unfold EoCases.__eo_prog_bool_xor_nrefl.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dxor_2dnrefl_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dxor_2dnrefl s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_xor_nrefl x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dxor_2dnrefl.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dxor_2dnrefl
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dxor_2dnrefl_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_xor_nrefl.case_0

theorem eo__24eo_5fprog_5fbool_2dxor_2dnrefl_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dxor_2dnrefl.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dxor_2dnrefl
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dxor_2dnrefl s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_xor_nrefl x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dxor_2dnrefl_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dxor_2drefl_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dxor_2drefl s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_xor_refl.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_xor_refl.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dxor_2drefl
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_xor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v4 h_v5 hinv6 s6 v4 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bool_xor_refl.case_0 using hn_a0

/-- logos's `__eo_prog_bool_xor_refl` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dxor_2drefl.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_xor_refl x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_xor_refl.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_xor_refl
  unfold EoCases.__eo_prog_bool_xor_refl.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dxor_2drefl_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dxor_2drefl s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_xor_refl x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dxor_2drefl.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dxor_2drefl
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dxor_2drefl_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_xor_refl.case_0

theorem eo__24eo_5fprog_5fbool_2dxor_2drefl_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dxor_2drefl.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dxor_2drefl
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dxor_2drefl s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_xor_refl x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dxor_2drefl_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbool_2dxor_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbool_2dxor_2dtrue s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bool_xor_true.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bool_xor_true.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbool_2dxor_2dtrue
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_xor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_not.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv8 s8 v5 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bool_xor_true.case_0 using hn_a0

/-- logos's `__eo_prog_bool_xor_true` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbool_2dxor_2dtrue.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bool_xor_true x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bool_xor_true.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bool_xor_true
  unfold EoCases.__eo_prog_bool_xor_true.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbool_2dxor_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbool_2dxor_2dtrue s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bool_xor_true x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbool_2dxor_2dtrue.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbool_2dxor_2dtrue
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbool_2dxor_2dtrue_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bool_xor_true.case_0

theorem eo__24eo_5fprog_5fbool_2dxor_2dtrue_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbool_2dxor_2dtrue.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbool_2dxor_2dtrue
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbool_2dxor_2dtrue s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bool_xor_true x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbool_2dxor_2dtrue_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2640000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) (hn_a7 : x_a7 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_and_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_and_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v4 h_v6 h_v7 dropping h_a8 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v7 a6 with h_v7 h_a6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v14, x_v14, h_v14⟩ else hinv2 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v14 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v17 h_v19 h_v20 dropping h_a9 h_v10 h_v11 h_v12 h_v14 h_v16 hinv2 s2 v10 v11 v12 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v20 a5 with h_v20 h_a5 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v17 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v23 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__2d.constant s3 hinv3 h64 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v26 h_v27 dropping h_v17 h_v19 h_v20 h_v21 h_v23 hinv3 s3 v17 v19 v20 v21 v23
  pat_same v26 v28 with h_v26 h_v28 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__40bvsize.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v30 h_v31 dropping h_v26 h_v27 h_v28 hinv4 s4 v26 v27 v28
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v34 as ⟨v37, v38, x_v37, x_v38, h_v37, h_v38, hn_v37, hn_v38⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo_concat.constant s5 hinv5 h64 as ⟨v39, s6, hinv6, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v35 h_v37 h_v38 dropping h_v30 h_v31 h_v32 h_v34 hinv5 s5 v30 v31 v32 v34
  pat_same v37 v39 with h_v37 h_v39 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v38 a3 with h_v38 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v35 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo_concat.constant s6 hinv6 h64 as ⟨v46, s7, hinv7, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v42 h_v44 h_v45 dropping h_v35 h_v37 h_v38 h_v39 h_v41 hinv6 s6 v35 v37 v38 v39 v41
  pat_same v44 v46 with h_v44 h_v46 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v45 a2 with h_v45 h_a2 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v42 a4 with h_v42 h_a4 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by scalar_tac) hinv7 h64 as ⟨v47, s8, hinv8, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 dropping h_v42 h_v44 h_v45 h_v46 hinv7 s7 v42 v44 v45 v46
  pat_same v24 v47 with h_v24 h_v47 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a10 as ⟨v49, x_v49, h_v49⟩ else hinv8 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v49 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v51 as ⟨v54, v55, x_v54, x_v55, h_v54, h_v55, hn_v54, hn_v55⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v56, s9, hinv9, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v52 h_v54 h_v55 dropping h_a10 h_v24 h_v47 h_v49 h_v51 hinv8 s8 v24 v47 v49 v51
  pat_same v54 v56 with h_v54 h_v56 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v55 a7 with h_v55 h_a7 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v52 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v58 as ⟨v61, v62, x_v61, x_v62, h_v61, h_v62, hn_v61, hn_v62⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__2d.constant s9 hinv9 h64 as ⟨v63, s10, hinv10, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v59 h_v61 h_v62 dropping h_v52 h_v54 h_v55 h_v56 h_v58 hinv9 s9 v52 v54 v55 v56 v58
  pat_same v61 v63 with h_v61 h_v63 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_unapply h_v62 as ⟨v65, v66, x_v65, x_v66, h_v65, h_v66, hn_v65, hn_v66⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__40bvsize.constant s10 hinv10 h64 as ⟨v67, s11, hinv11, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v59 h_v65 h_v66 dropping h_v61 h_v62 h_v63 hinv10 s10 v61 v62 v63
  pat_same v65 v67 with h_v65 h_v67 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  pat_same v66 a2 with h_v66 h_a2 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by scalar_tac) hinv11 h64 as ⟨v68, s12, hinv12, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v59 dropping h_v65 h_v66 h_v67 hinv11 s11 v65 v66 v67
  pat_same v59 v68 with h_v59 h_v68 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_and_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v69, s13, hinv13, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 dropping h_v59 h_v68 hinv12 s12 v59 v68
  store_step with CtorSpec.eo_bvand.constant s13 hinv13 h64 as ⟨v70, s14, hinv14, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 dropping hinv13 s13
  store_step with CtorSpec.eo_bvand.constant s14 hinv14 h64 as ⟨v71, s15, hinv15, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 dropping hinv14 s14
  store_step with CtorSpec.eo_concat.constant s15 hinv15 h64 as ⟨v72, s16, hinv16, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 dropping hinv15 s15
  store_step with CtorSpec.eo_concat.constant s16 hinv16 h64 as ⟨v73, s17, hinv17, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 dropping hinv16 s16
  store_step with Store.apply_rep s17 v73 a3 _ _ hinv17 h64 h_v73 h_a3 (by ns_tac) (by ns_tac) as ⟨v74, s18, hinv18, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 dropping h_v73 hinv17 s17 v73
  store_step with CtorSpec.eo_concat.constant s18 hinv18 h64 as ⟨v75, s19, hinv19, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 dropping hinv18 s18
  store_step with Store.apply_rep s19 v75 a2 _ _ hinv19 h64 h_v75 h_a2 (by ns_tac) (by ns_tac) as ⟨v76, s20, hinv20, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 dropping h_v75 hinv19 s19 v75
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s20 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv20 h64 as ⟨v77, s21, hinv21, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 h_v76 dropping hinv20 s20
  store_step with Store.apply_rep s21 v76 v77 _ _ hinv21 h64 h_v76 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s22, hinv22, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 dropping h_v76 h_v77 hinv21 s21 v76 v77
  store_step with Store.apply_rep s22 v74 v78 _ _ hinv22 h64 h_v74 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s23, hinv23, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 dropping h_v74 h_v78 hinv22 s22 v74 v78
  step as ⟨e_v80, he_v80⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s23 e_v80 (by rw [he_v80]; rfl) h_v72 h_a4 h_v79 hinv23 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v80, s24, hinv24, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 dropping h_v72 h_v79 he_v80 hinv23 e_v80 s23 v72 v79
  store_step with Store.apply_mk_rep s24 v71 v80 _ _ hinv24 h64 h_v71 h_v80 as ⟨v81, s25, hinv25, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 dropping h_v71 h_v80 hinv24 s24 v71 v80
  store_step with Store.apply_mk_rep s25 v81 a1 _ _ hinv25 h64 h_v81 h_a1 as ⟨v82, s26, hinv26, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 dropping h_v81 hinv25 s25 v81
  step as ⟨e_v83, he_v83⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s26 e_v83 (by rw [he_v83]; rfl) h_v70 h_a0 h_v82 hinv26 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v83, s27, hinv27, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 dropping h_v70 h_v82 he_v83 hinv26 e_v83 s26 v70 v82
  store_step with Store.apply_mk_rep s27 v69 v83 _ _ hinv27 h64 h_v69 h_v83 as ⟨v84, s28, hinv28, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 dropping h_v69 h_v83 hinv27 s27 v69 v83
  store_step with CtorSpec.eo_concat.constant s28 hinv28 h64 as ⟨v85, s29, hinv29, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 dropping hinv28 s28
  store_step with CtorSpec.eo_bvand.constant s29 hinv29 h64 as ⟨v86, s30, hinv30, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 dropping hinv29 s29
  step as ⟨e_v87, he_v87⟩
  store_step with CtorSpec.eo_extract.construct s30 e_v87 (by rw [he_v87]; rfl) h_a5 h_a6 hinv30 h64 as ⟨v87, s31, hinv31, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 dropping he_v87 hinv30 e_v87 s30
  store_step with CtorSpec.eo_bvand.constant s31 hinv31 h64 as ⟨v88, s32, hinv32, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 dropping hinv31 s31
  store_step with CtorSpec.eo_bvand.constant s32 hinv32 h64 as ⟨v89, s33, hinv33, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 h_v88 dropping hinv32 s32
  step as ⟨e_v90, he_v90⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s33 e_v90 (by rw [he_v90]; rfl) h_v89 h_a0 h_a1 hinv33 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v90, s34, hinv34, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 h_v88 dropping h_v89 he_v90 hinv33 e_v90 s33 v89
  step as ⟨e_v91, he_v91⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s34 e_v91 (by rw [he_v91]; rfl) h_v88 h_v90 hinv34 h64 (hG.rem hrem) op_not_left_eo_bvand op_nil_apply_eo_bvand as ⟨v91, s35, hinv35, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 dropping h_v88 h_v90 he_v91 hinv34 e_v91 s34 v88 v90
  store_step with Store.apply_mk_rep s35 v87 v91 _ _ hinv35 h64 h_v87 h_v91 as ⟨v92, s36, hinv36, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 dropping h_v87 h_v91 hinv35 s35 v87 v91
  store_step with Store.apply_mk_rep s36 v86 v92 _ _ hinv36 h64 h_v86 h_v92 as ⟨v93, s37, hinv37, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 dropping h_v86 h_v92 hinv36 s36 v86 v92
  store_step with CtorSpec.eo_bvand.constant s37 hinv37 h64 as ⟨v94, s38, hinv38, h_v94⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 dropping hinv37 s37
  store_step with CtorSpec.eo_concat.constant s38 hinv38 h64 as ⟨v95, s39, hinv39, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 dropping hinv38 s38
  store_step with CtorSpec.eo_concat.constant s39 hinv39 h64 as ⟨v96, s40, hinv40, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 dropping hinv39 s39
  store_step with CtorSpec.eo_concat.constant s40 hinv40 h64 as ⟨v97, s41, hinv41, h_v97⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 dropping hinv40 s40
  store_step with Store.apply_rep s41 v97 a3 _ _ hinv41 h64 h_v97 h_a3 (by ns_tac) (by ns_tac) as ⟨v98, s42, hinv42, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 dropping h_a3 h_v97 hinv41 s41 v97
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s42 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv42 h64 as ⟨v99, s43, hinv43, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 h_v98 dropping hinv42 s42
  store_step with Store.apply_rep s43 v98 v99 _ _ hinv43 h64 h_v98 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s44, hinv44, h_v100⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 dropping h_v98 h_v99 hinv43 s43 v98 v99
  step as ⟨e_v101, he_v101⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s44 e_v101 (by rw [he_v101]; rfl) h_v96 h_a4 h_v100 hinv44 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v101, s45, hinv45, h_v101⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 dropping h_a4 h_v100 h_v96 he_v101 hinv44 e_v101 s44 v100 v96
  step as ⟨e_v102, he_v102⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s45 e_v102 (by rw [he_v102]; rfl) h_v95 h_v101 hinv45 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v102, s46, hinv46, h_v102⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 dropping h_v101 h_v95 he_v102 hinv45 e_v102 s45 v101 v95
  store_step with Store.apply_mk_rep s46 v94 v102 _ _ hinv46 h64 h_v94 h_v102 as ⟨v103, s47, hinv47, h_v103⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 dropping h_v102 h_v94 hinv46 s46 v102 v94
  store_step with CtorSpec.eo_bvand.constant s47 hinv47 h64 as ⟨v104, s48, hinv48, h_v104⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v103 dropping hinv47 s47
  step as ⟨e_v105, he_v105⟩
  store_step with CtorSpec.eo_extract.construct s48 e_v105 (by rw [he_v105]; rfl) h_a5 h_a6 hinv48 h64 as ⟨v105, s49, hinv49, h_v105⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 dropping h_a5 h_a6 he_v105 hinv48 e_v105 s48
  store_step with CtorSpec.eo_bvand.constant s49 hinv49 h64 as ⟨v106, s50, hinv50, h_v106⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 dropping hinv49 s49
  store_step with CtorSpec.eo_bvand.constant s50 hinv50 h64 as ⟨v107, s51, hinv51, h_v107⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 h_v106 dropping hinv50 s50
  step as ⟨e_v108, he_v108⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s51 e_v108 (by rw [he_v108]; rfl) h_v107 h_a0 h_a1 hinv51 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v108, s52, hinv52, h_v108⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 h_v106 dropping h_v107 he_v108 hinv51 e_v108 s51 v107
  step as ⟨e_v109, he_v109⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s52 e_v109 (by rw [he_v109]; rfl) h_v106 h_v108 hinv52 h64 (hG.rem hrem) op_not_left_eo_bvand op_nil_apply_eo_bvand as ⟨v109, s53, hinv53, h_v109⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 dropping h_v106 h_v108 he_v109 hinv52 e_v109 s52 v106 v108
  store_step with Store.apply_mk_rep s53 v105 v109 _ _ hinv53 h64 h_v105 h_v109 as ⟨v110, s54, hinv54, h_v110⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 dropping h_v105 h_v109 hinv53 s53 v105 v109
  store_step with ih.eo__24eo_5ftypeof s54 v110 _ hinv54 h64 (hG.rem hrem) h_v110 as ⟨v111, s55, hinv55, h_v111⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 dropping h_v110 hinv54 s54 v110
  store_step with ih.eo__24eo_5fnil s55 v104 v111 _ _ hinv55 h64 (hG.rem hrem) h_v104 h_v111 as ⟨v112, s56, hinv56, h_v112⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 dropping h_v104 h_v111 hinv55 s55 v104 v111
  store_step with Store.apply_mk_rep s56 v103 v112 _ _ hinv56 h64 h_v103 h_v112 as ⟨v113, s57, hinv57, h_v113⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 dropping h_v103 h_v112 hinv56 s56 v103 v112
  store_step with Store.apply_mk_rep s57 v93 v113 _ _ hinv57 h64 h_v93 h_v113 as ⟨v114, s58, hinv58, h_v114⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 dropping h_v113 h_v93 hinv57 s57 v113 v93
  store_step with Store.apply_mk_rep s58 v85 v114 _ _ hinv58 h64 h_v85 h_v114 as ⟨v115, s59, hinv59, h_v115⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 dropping h_v114 h_v85 hinv58 s58 v114 v85
  store_step with CtorSpec.eo_concat.constant s59 hinv59 h64 as ⟨v116, s60, hinv60, h_v116⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 dropping hinv59 s59
  store_step with CtorSpec.eo_bvand.constant s60 hinv60 h64 as ⟨v117, s61, hinv61, h_v117⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 dropping hinv60 s60
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s61 0#u32 (0) (by scalar_tac) hinv61 h64 as ⟨v118, s62, hinv62, h_v118⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 dropping hinv61 s61
  step as ⟨e_v119, he_v119⟩
  store_step with CtorSpec.eo_extract.construct s62 e_v119 (by rw [he_v119]; rfl) h_a7 h_v118 hinv62 h64 as ⟨v119, s63, hinv63, h_v119⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 dropping h_v118 he_v119 hinv62 e_v119 s62 v118
  store_step with CtorSpec.eo_bvand.constant s63 hinv63 h64 as ⟨v120, s64, hinv64, h_v120⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 dropping hinv63 s63
  store_step with CtorSpec.eo_bvand.constant s64 hinv64 h64 as ⟨v121, s65, hinv65, h_v121⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 h_v120 dropping hinv64 s64
  step as ⟨e_v122, he_v122⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s65 e_v122 (by rw [he_v122]; rfl) h_v121 h_a0 h_a1 hinv65 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v122, s66, hinv66, h_v122⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 h_v120 dropping h_v121 he_v122 hinv65 e_v122 s65 v121
  step as ⟨e_v123, he_v123⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s66 e_v123 (by rw [he_v123]; rfl) h_v120 h_v122 hinv66 h64 (hG.rem hrem) op_not_left_eo_bvand op_nil_apply_eo_bvand as ⟨v123, s67, hinv67, h_v123⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 dropping h_v120 h_v122 he_v123 hinv66 e_v123 s66 v120 v122
  store_step with Store.apply_mk_rep s67 v119 v123 _ _ hinv67 h64 h_v119 h_v123 as ⟨v124, s68, hinv68, h_v124⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 dropping h_v119 h_v123 hinv67 s67 v119 v123
  store_step with Store.apply_mk_rep s68 v117 v124 _ _ hinv68 h64 h_v117 h_v124 as ⟨v125, s69, hinv69, h_v125⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 dropping h_v117 h_v124 hinv68 s68 v117 v124
  store_step with CtorSpec.eo_bvand.constant s69 hinv69 h64 as ⟨v126, s70, hinv70, h_v126⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v125 dropping hinv69 s69
  store_step with Store.apply_rep s70 v126 a2 _ _ hinv70 h64 h_v126 h_a2 (by ns_tac) (by ns_tac) as ⟨v127, s71, hinv71, h_v127⟩ growing hG carrying h_a0 h_a1 h_a7 h_v84 h_v115 h_v116 h_v125 dropping h_a2 h_v126 hinv70 s70 v126
  store_step with CtorSpec.eo_bvand.constant s71 hinv71 h64 as ⟨v128, s72, hinv72, h_v128⟩ growing hG carrying h_a0 h_a1 h_a7 h_v84 h_v115 h_v116 h_v125 h_v127 dropping hinv71 s71
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s72 0#u32 (0) (by scalar_tac) hinv72 h64 as ⟨v129, s73, hinv73, h_v129⟩ growing hG carrying h_a0 h_a1 h_a7 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping hinv72 s72
  step as ⟨e_v130, he_v130⟩
  store_step with CtorSpec.eo_extract.construct s73 e_v130 (by rw [he_v130]; rfl) h_a7 h_v129 hinv73 h64 as ⟨v130, s74, hinv74, h_v130⟩ growing hG carrying h_a0 h_a1 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping h_a7 h_v129 he_v130 hinv73 e_v130 s73 v129
  store_step with CtorSpec.eo_bvand.constant s74 hinv74 h64 as ⟨v131, s75, hinv75, h_v131⟩ growing hG carrying h_a0 h_a1 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 dropping hinv74 s74
  store_step with CtorSpec.eo_bvand.constant s75 hinv75 h64 as ⟨v132, s76, hinv76, h_v132⟩ growing hG carrying h_a0 h_a1 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 h_v131 dropping hinv75 s75
  step as ⟨e_v133, he_v133⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s76 e_v133 (by rw [he_v133]; rfl) h_v132 h_a0 h_a1 hinv76 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v133, s77, hinv77, h_v133⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 h_v131 dropping h_a0 h_a1 h_v132 he_v133 hinv76 e_v133 s76 v132
  step as ⟨e_v134, he_v134⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s77 e_v134 (by rw [he_v134]; rfl) h_v131 h_v133 hinv77 h64 (hG.rem hrem) op_not_left_eo_bvand op_nil_apply_eo_bvand as ⟨v134, s78, hinv78, h_v134⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 dropping h_v131 h_v133 he_v134 hinv77 e_v134 s77 v131 v133
  store_step with Store.apply_mk_rep s78 v130 v134 _ _ hinv78 h64 h_v130 h_v134 as ⟨v135, s79, hinv79, h_v135⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping h_v130 h_v134 hinv78 s78 v130 v134
  store_step with ih.eo__24eo_5ftypeof s79 v135 _ hinv79 h64 (hG.rem hrem) h_v135 as ⟨v136, s80, hinv80, h_v136⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping h_v135 hinv79 s79 v135
  store_step with ih.eo__24eo_5fnil s80 v128 v136 _ _ hinv80 h64 (hG.rem hrem) h_v128 h_v136 as ⟨v137, s81, hinv81, h_v137⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 dropping h_v128 h_v136 hinv80 s80 v128 v136
  store_step with Store.apply_mk_rep s81 v127 v137 _ _ hinv81 h64 h_v127 h_v137 as ⟨v138, s82, hinv82, h_v138⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 dropping h_v127 h_v137 hinv81 s81 v127 v137
  store_step with Store.apply_mk_rep s82 v125 v138 _ _ hinv82 h64 h_v125 h_v138 as ⟨v139, s83, hinv83, h_v139⟩ growing hG carrying h_v84 h_v115 h_v116 dropping h_v125 h_v138 hinv82 s82 v125 v138
  store_step with Store.apply_mk_rep s83 v116 v139 _ _ hinv83 h64 h_v116 h_v139 as ⟨v140, s84, hinv84, h_v140⟩ growing hG carrying h_v84 h_v115 dropping h_v116 h_v139 hinv83 s83 v116 v139
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s84 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv84 h64 as ⟨v141, s85, hinv85, h_v141⟩ growing hG carrying h_v84 h_v115 h_v140 dropping hinv84 s84
  store_step with Store.apply_mk_rep s85 v140 v141 _ _ hinv85 h64 h_v140 h_v141 as ⟨v142, s86, hinv86, h_v142⟩ growing hG carrying h_v84 h_v115 dropping h_v140 h_v141 hinv85 s85 v140 v141
  store_step with Store.apply_mk_rep s86 v115 v142 _ _ hinv86 h64 h_v115 h_v142 as ⟨v143, s87, hinv87, h_v143⟩ growing hG carrying h_v84 dropping h_v115 h_v142 hinv86 s86 v115 v142
  store_step with Store.apply_mk_rep s87 v84 v143 _ _ hinv87 h64 h_v84 h_v143 as ⟨v144, s88, hinv88, h_v144⟩ growing hG carrying dropping h_v143 h_v84 hinv87 s87 v143 v84
  case_done hinv88 hG with h_v144 in EoCases.__eo_prog_bv_and_concat_pullup.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24 hn_v26 hn_v27 hn_v30 hn_v31 hn_v34 hn_v35 hn_v37 hn_v38 hn_v41 hn_v42 hn_v44 hn_v45 hn_v51 hn_v52 hn_v54 hn_v55 hn_v58 hn_v59 hn_v61 hn_v62 hn_v65 hn_v66

/-- logos's `__eo_prog_bv_and_concat_pullup` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) (hw_a10 : Valid.valid x_a10) :
    __eo_prog_bv_and_concat_pullup x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else if x_a7 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_and_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_and_concat_pullup
  unfold EoCases.__eo_prog_bv_and_concat_pullup.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) :
    body_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_and_concat_pullup x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9) (by valid_tac hinv h_a10)]
  unfold body_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  stuck_check h_a7 : x_a7 as hn_a7 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hc0 in EoCases.__eo_prog_bv_and_concat_pullup.case_0

theorem eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10
  unfold eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (fun s' t => Represents.rep s' t (__eo_prog_bv_and_concat_pullup x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dand_2dconcat_2dpullup_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn) (by congr_one h_a10 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_and_simplify_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_and_simplify_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  pat_same v7 a4 with h_v7 h_a4 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  pat_same v11 a3 with h_v11 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_simplify_1.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvand.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 dropping hinv3 s3
  store_step with CtorSpec.eo_bvand.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping hinv4 s4
  store_step with CtorSpec.eo_bvnot.constant s5 hinv5 h64 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v15 dropping hinv5 s5
  store_step with Store.apply_rep s6 v16 a3 _ _ hinv6 h64 h_v16 h_a3 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v15 dropping h_v16 hinv6 s6 v16
  store_step with Store.apply_rep s7 v15 v17 _ _ hinv7 h64 h_v15 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping h_v15 h_v17 hinv7 s7 v15 v17
  store_step with CtorSpec.eo_bvand.constant s8 hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v18 dropping hinv8 s8
  store_step with CtorSpec.eo_bvand.constant s9 hinv9 h64 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v18 h_v19 dropping hinv9 s9
  store_step with Store.apply_rep s10 v20 a3 _ _ hinv10 h64 h_v20 h_a3 (by ns_tac) (by ns_tac) as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v13 h_v14 h_v18 h_v19 dropping h_a3 h_v20 hinv10 s10 v20
  store_step with Store.apply_rep s11 v21 a2 _ _ hinv11 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a1 h_a4 h_v13 h_v14 h_v18 h_v19 dropping h_a2 h_v21 hinv11 s11 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v23 (by rw [he_v23]; rfl) h_v19 h_a1 h_v22 hinv12 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 h_a4 h_v13 h_v14 h_v18 dropping h_a1 h_v19 h_v22 he_v23 hinv12 e_v23 s12 v19 v22
  store_step with Store.apply_mk_rep s13 v18 v23 _ _ hinv13 h64 h_v18 h_v23 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a0 h_a4 h_v13 h_v14 dropping h_v18 h_v23 hinv13 s13 v18 v23
  step as ⟨e_v25, he_v25⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s14 e_v25 (by rw [he_v25]; rfl) h_v14 h_a0 h_v24 hinv14 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_a4 h_v13 dropping h_a0 h_v14 h_v24 he_v25 hinv14 e_v25 s14 v14 v24
  store_step with Store.apply_mk_rep s15 v13 v25 _ _ hinv15 h64 h_v13 h_v25 as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_a4 dropping h_v13 h_v25 hinv15 s15 v13 v25
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v27 (by rw [he_v27]; rfl) h_a4 hinv16 h64 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_v26 dropping h_a4 he_v27 hinv16 e_v27 s16
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_v26 h_v27 dropping hinv17 s17
  store_step with Store.apply_rep s18 v27 v28 _ _ hinv18 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_v26 dropping h_v27 h_v28 hinv18 s18 v27 v28
  store_step with Store.apply_mk_rep s19 v26 v29 _ _ hinv19 h64 h_v26 h_v29 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying dropping h_v26 h_v29 hinv19 s19 v26 v29
  case_done hinv20 hG with h_v30 in EoCases.__eo_prog_bv_and_simplify_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- logos's `__eo_prog_bv_and_simplify_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_and_simplify_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_and_simplify_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_and_simplify_1
  unfold EoCases.__eo_prog_bv_and_simplify_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_and_simplify_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_and_simplify_1.case_0

theorem eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_and_simplify_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_and_simplify_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_and_simplify_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  pat_same v7 a4 with h_v7 h_a4 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  pat_same v11 a3 with h_v11 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_and_simplify_2.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvand.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 dropping hinv3 s3
  store_step with CtorSpec.eo_bvand.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping hinv4 s4
  store_step with Store.apply_rep s5 v15 a3 _ _ hinv5 h64 h_v15 h_a3 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 dropping h_v15 hinv5 s5 v15
  store_step with CtorSpec.eo_bvand.constant s6 hinv6 h64 as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v16 dropping hinv6 s6
  store_step with CtorSpec.eo_bvand.constant s7 hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v16 h_v17 dropping hinv7 s7
  store_step with CtorSpec.eo_bvnot.constant s8 hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v13 h_v14 h_v16 h_v17 h_v18 dropping hinv8 s8
  store_step with Store.apply_rep s9 v19 a3 _ _ hinv9 h64 h_v19 h_a3 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v13 h_v14 h_v16 h_v17 h_v18 dropping h_a3 h_v19 hinv9 s9 v19
  store_step with Store.apply_rep s10 v18 v20 _ _ hinv10 h64 h_v18 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v13 h_v14 h_v16 h_v17 dropping h_v18 h_v20 hinv10 s10 v18 v20
  store_step with Store.apply_rep s11 v21 a2 _ _ hinv11 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a1 h_a4 h_v13 h_v14 h_v16 h_v17 dropping h_a2 h_v21 hinv11 s11 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v23 (by rw [he_v23]; rfl) h_v17 h_a1 h_v22 hinv12 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 h_a4 h_v13 h_v14 h_v16 dropping h_a1 h_v17 h_v22 he_v23 hinv12 e_v23 s12 v17 v22
  store_step with Store.apply_mk_rep s13 v16 v23 _ _ hinv13 h64 h_v16 h_v23 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a0 h_a4 h_v13 h_v14 dropping h_v16 h_v23 hinv13 s13 v16 v23
  step as ⟨e_v25, he_v25⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s14 e_v25 (by rw [he_v25]; rfl) h_v14 h_a0 h_v24 hinv14 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_a4 h_v13 dropping h_a0 h_v14 h_v24 he_v25 hinv14 e_v25 s14 v14 v24
  store_step with Store.apply_mk_rep s15 v13 v25 _ _ hinv15 h64 h_v13 h_v25 as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_a4 dropping h_v13 h_v25 hinv15 s15 v13 v25
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v27 (by rw [he_v27]; rfl) h_a4 hinv16 h64 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_v26 dropping h_a4 he_v27 hinv16 e_v27 s16
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_v26 h_v27 dropping hinv17 s17
  store_step with Store.apply_rep s18 v27 v28 _ _ hinv18 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_v26 dropping h_v27 h_v28 hinv18 s18 v27 v28
  store_step with Store.apply_mk_rep s19 v26 v29 _ _ hinv19 h64 h_v26 h_v29 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying dropping h_v26 h_v29 hinv19 s19 v26 v29
  case_done hinv20 hG with h_v30 in EoCases.__eo_prog_bv_and_simplify_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- logos's `__eo_prog_bv_and_simplify_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_and_simplify_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_and_simplify_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_and_simplify_2
  unfold EoCases.__eo_prog_bv_and_simplify_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_and_simplify_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_and_simplify_2.case_0

theorem eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_and_simplify_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ashr_by_const_0.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ashr_by_const_0.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvashr.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_a1 he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_a0 h_v7 hinv8 s8 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bv_ashr_by_const_0.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ashr_by_const_0` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ashr_by_const_0 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ashr_by_const_0.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ashr_by_const_0
  unfold EoCases.__eo_prog_bv_ashr_by_const_0.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ashr_by_const_0 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ashr_by_const_0.case_0

theorem eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ashr_by_const_0 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d0_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ashr_by_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ashr_by_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v25 h_v27 h_v28 dropping h_a5 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_same v28 a3 with h_v28 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__2d.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v32 h_v38 h_v39 dropping h_v34 h_v35 h_v36 hinv6 s6 v34 v35 v36
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  pat_same v39 a0 with h_v39 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by scalar_tac) hinv7 h64 as ⟨v41, s8, hinv8, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v32 dropping h_v38 h_v39 h_v40 hinv7 s7 v38 v39 v40
  pat_same v32 v41 with h_v32 h_v41 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v42, s9, hinv9, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v32 h_v41 hinv8 s8 v32 v41
  store_step with CtorSpec.eo_bvashr.constant s9 hinv9 h64 as ⟨v43, s10, hinv10, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v42 dropping hinv9 s9
  store_step with Store.apply_rep s10 v43 a0 _ _ hinv10 h64 h_v43 h_a0 (by ns_tac) (by ns_tac) as ⟨v44, s11, hinv11, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v42 dropping h_v43 hinv10 s10 v43
  step as ⟨e_v45, he_v45⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v45 (by rw [he_v45]; rfl) h_a2 hinv11 h64 as ⟨v45, s12, hinv12, h_v45⟩ growing hG carrying h_a0 h_a1 h_a3 h_v42 h_v44 dropping h_a2 he_v45 hinv11 e_v45 s11
  store_step with Store.apply_rep s12 v45 a1 _ _ hinv12 h64 h_v45 h_a1 (by ns_tac) (by ns_tac) as ⟨v46, s13, hinv13, h_v46⟩ growing hG carrying h_a0 h_a1 h_a3 h_v42 h_v44 dropping h_v45 hinv12 s12 v45
  store_step with Store.apply_rep s13 v44 v46 _ _ hinv13 h64 h_v44 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s14, hinv14, h_v47⟩ growing hG carrying h_a0 h_a1 h_a3 h_v42 dropping h_v44 h_v46 hinv13 s13 v44 v46
  store_step with Store.apply_rep s14 v42 v47 _ _ hinv14 h64 h_v42 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s15, hinv15, h_v48⟩ growing hG carrying h_a0 h_a1 h_a3 dropping h_v42 h_v47 hinv14 s14 v42 v47
  store_step with CtorSpec.eo_concat.constant s15 hinv15 h64 as ⟨v49, s16, hinv16, h_v49⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 dropping hinv15 s15
  step as ⟨e_v50, he_v50⟩
  store_step with CtorSpec.eo_repeat.construct s16 e_v50 (by rw [he_v50]; rfl) h_a1 hinv16 h64 as ⟨v50, s17, hinv17, h_v50⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 dropping he_v50 hinv16 e_v50 s16
  step as ⟨e_v51, he_v51⟩
  store_step with CtorSpec.eo_extract.construct s17 e_v51 (by rw [he_v51]; rfl) h_a3 h_a3 hinv17 h64 as ⟨v51, s18, hinv18, h_v51⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 h_v50 dropping he_v51 hinv17 e_v51 s17
  store_step with Store.apply_rep s18 v51 a0 _ _ hinv18 h64 h_v51 h_a0 (by ns_tac) (by ns_tac) as ⟨v52, s19, hinv19, h_v52⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 h_v50 dropping h_v51 hinv18 s18 v51
  store_step with Store.apply_rep s19 v50 v52 _ _ hinv19 h64 h_v50 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s20, hinv20, h_v53⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 dropping h_v50 h_v52 hinv19 s19 v50 v52
  store_step with Store.apply_rep s20 v49 v53 _ _ hinv20 h64 h_v49 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s21, hinv21, h_v54⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 dropping h_v49 h_v53 hinv20 s20 v49 v53
  store_step with CtorSpec.eo_concat.constant s21 hinv21 h64 as ⟨v55, s22, hinv22, h_v55⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v54 dropping hinv21 s21
  step as ⟨e_v56, he_v56⟩
  store_step with CtorSpec.eo_extract.construct s22 e_v56 (by rw [he_v56]; rfl) h_a3 h_a1 hinv22 h64 as ⟨v56, s23, hinv23, h_v56⟩ growing hG carrying h_a0 h_v48 h_v54 h_v55 dropping h_a1 h_a3 he_v56 hinv22 e_v56 s22
  store_step with Store.apply_rep s23 v56 a0 _ _ hinv23 h64 h_v56 h_a0 (by ns_tac) (by ns_tac) as ⟨v57, s24, hinv24, h_v57⟩ growing hG carrying h_v48 h_v54 h_v55 dropping h_a0 h_v56 hinv23 s23 v56
  store_step with Store.apply_rep s24 v55 v57 _ _ hinv24 h64 h_v55 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s25, hinv25, h_v58⟩ growing hG carrying h_v48 h_v54 dropping h_v55 h_v57 hinv24 s24 v55 v57
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s25 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv25 h64 as ⟨v59, s26, hinv26, h_v59⟩ growing hG carrying h_v48 h_v54 h_v58 dropping hinv25 s25
  store_step with Store.apply_rep s26 v58 v59 _ _ hinv26 h64 h_v58 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s27, hinv27, h_v60⟩ growing hG carrying h_v48 h_v54 dropping h_v58 h_v59 hinv26 s26 v58 v59
  store_step with Store.apply_rep s27 v54 v60 _ _ hinv27 h64 h_v54 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s28, hinv28, h_v61⟩ growing hG carrying h_v48 dropping h_v54 h_v60 hinv27 s27 v54 v60
  store_step with Store.apply_rep s28 v48 v61 _ _ hinv28 h64 h_v48 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s29, hinv29, h_v62⟩ growing hG carrying dropping h_v48 h_v61 hinv28 s28 v48 v61
  case_done hinv29 hG with h_v62 in EoCases.__eo_prog_bv_ashr_by_const_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39

/-- logos's `__eo_prog_bv_ashr_by_const_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_ashr_by_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ashr_by_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ashr_by_const_1
  unfold EoCases.__eo_prog_bv_ashr_by_const_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ashr_by_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ashr_by_const_1.case_0

theorem eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_ashr_by_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ashr_by_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ashr_by_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v25 h_v27 h_v28 dropping h_a6 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3c.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v25 h_v32 h_v34 h_v35 dropping h_v27 h_v28 h_v29 h_v31 hinv5 s5 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v35 a1 with h_v35 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v25 h_v38 h_v39 dropping h_v32 h_v34 h_v35 h_v36 hinv6 s6 v32 v34 v35 v36
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v25 h_v42 h_v43 dropping h_v38 h_v39 h_v40 hinv7 s7 v38 v39 v40
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v43 a0 with h_v43 h_a0 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v45, s9, hinv9, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v25 dropping h_v42 h_v43 h_v44 hinv8 s8 v42 v43 v44
  pat_same v25 v45 with h_v25 h_v45 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v47, x_v47, h_v47⟩ else hinv9 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v47 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v49 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v50 h_v52 h_v53 dropping h_a7 h_v25 h_v45 h_v47 h_v49 hinv9 s9 v25 v45 v47 v49
  pat_same v52 v54 with h_v52 h_v54 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v53 a3 with h_v53 h_a3 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v50 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v56 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v61, s11, hinv11, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v57 h_v59 h_v60 dropping h_v50 h_v52 h_v53 h_v54 h_v56 hinv10 s10 v50 v52 v53 v54 v56
  pat_same v59 v61 with h_v59 h_v61 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v57 h_v63 h_v64 dropping h_v59 h_v60 h_v61 hinv11 s11 v59 v60 v61
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v64 a0 with h_v64 h_a0 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 1#u32 (1) (by scalar_tac) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v57 dropping h_v63 h_v64 h_v65 hinv12 s12 v63 v64 v65
  pat_same v57 v66 with h_v57 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v68, x_v68, h_v68⟩ else hinv13 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v68 as ⟨v70, v71, x_v70, x_v71, h_v70, h_v71, hn_v70, hn_v71⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v70 as ⟨v73, v74, x_v73, x_v74, h_v73, h_v74, hn_v73, hn_v74⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v75, s14, hinv14, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v73 h_v74 dropping h_a8 h_v57 h_v66 h_v68 h_v70 hinv13 s13 v57 v66 v68 v70
  pat_same v73 v75 with h_v73 h_v75 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v74 a4 with h_v74 h_a4 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_unapply h_v71 as ⟨v77, v78, x_v77, x_v78, h_v77, h_v78, hn_v77, hn_v78⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s14 hinv14 h64 as ⟨v79, s15, hinv15, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v77 h_v78 dropping h_v71 h_v73 h_v74 h_v75 hinv14 s14 v71 v73 v74 v75
  pat_same v77 v79 with h_v77 h_v79 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  pat_same v78 a0 with h_v78 h_a0 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s15 hinv15 h64 as ⟨v80, s16, hinv16, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v77 h_v78 h_v79 hinv15 s15 v77 v78 v79
  store_step with CtorSpec.eo_bvashr.constant s16 hinv16 h64 as ⟨v81, s17, hinv17, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v80 dropping hinv16 s16
  store_step with Store.apply_rep s17 v81 a0 _ _ hinv17 h64 h_v81 h_a0 (by ns_tac) (by ns_tac) as ⟨v82, s18, hinv18, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v80 dropping h_v81 hinv17 s17 v81
  step as ⟨e_v83, he_v83⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s18 e_v83 (by rw [he_v83]; rfl) h_a2 hinv18 h64 as ⟨v83, s19, hinv19, h_v83⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v80 h_v82 dropping h_a2 he_v83 hinv18 e_v83 s18
  store_step with Store.apply_rep s19 v83 a1 _ _ hinv19 h64 h_v83 h_a1 (by ns_tac) (by ns_tac) as ⟨v84, s20, hinv20, h_v84⟩ growing hG carrying h_a0 h_a3 h_a4 h_v80 h_v82 dropping h_a1 h_v83 hinv19 s19 v83
  store_step with Store.apply_rep s20 v82 v84 _ _ hinv20 h64 h_v82 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s21, hinv21, h_v85⟩ growing hG carrying h_a0 h_a3 h_a4 h_v80 dropping h_v82 h_v84 hinv20 s20 v82 v84
  store_step with Store.apply_rep s21 v80 v85 _ _ hinv21 h64 h_v80 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s22, hinv22, h_v86⟩ growing hG carrying h_a0 h_a3 h_a4 dropping h_v80 h_v85 hinv21 s21 v80 v85
  step as ⟨e_v87, he_v87⟩
  store_step with CtorSpec.eo_repeat.construct s22 e_v87 (by rw [he_v87]; rfl) h_a4 hinv22 h64 as ⟨v87, s23, hinv23, h_v87⟩ growing hG carrying h_a0 h_a3 h_v86 dropping h_a4 he_v87 hinv22 e_v87 s22
  step as ⟨e_v88, he_v88⟩
  store_step with CtorSpec.eo_extract.construct s23 e_v88 (by rw [he_v88]; rfl) h_a3 h_a3 hinv23 h64 as ⟨v88, s24, hinv24, h_v88⟩ growing hG carrying h_a0 h_v86 h_v87 dropping h_a3 he_v88 hinv23 e_v88 s23
  store_step with Store.apply_rep s24 v88 a0 _ _ hinv24 h64 h_v88 h_a0 (by ns_tac) (by ns_tac) as ⟨v89, s25, hinv25, h_v89⟩ growing hG carrying h_v86 h_v87 dropping h_a0 h_v88 hinv24 s24 v88
  store_step with Store.apply_rep s25 v87 v89 _ _ hinv25 h64 h_v87 h_v89 (by ns_tac) (by ns_tac) as ⟨v90, s26, hinv26, h_v90⟩ growing hG carrying h_v86 dropping h_v87 h_v89 hinv25 s25 v87 v89
  store_step with Store.apply_rep s26 v86 v90 _ _ hinv26 h64 h_v86 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s27, hinv27, h_v91⟩ growing hG carrying dropping h_v86 h_v90 hinv26 s26 v86 v90
  case_done hinv27 hG with h_v91 in EoCases.__eo_prog_bv_ashr_by_const_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v42 hn_v43 hn_v49 hn_v50 hn_v52 hn_v53 hn_v56 hn_v57 hn_v59 hn_v60 hn_v63 hn_v64 hn_v70 hn_v71 hn_v73 hn_v74 hn_v77 hn_v78

/-- logos's `__eo_prog_bv_ashr_by_const_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) :
    __eo_prog_bv_ashr_by_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ashr_by_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ashr_by_const_2
  unfold EoCases.__eo_prog_bv_ashr_by_const_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) :
    body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ashr_by_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8)]
  unfold body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_ashr_by_const_2.case_0

theorem eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8
  unfold eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8) (fun s' t => Represents.rep s' t (__eo_prog_bv_ashr_by_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dashr_2dby_2dconst_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dashr_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dashr_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ashr_zero.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ashr_zero.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dashr_2dzero
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvashr.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s2 e_v2 (by rw [he_v2]; rfl) h_a1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping he_v2 hinv2 e_v2 s2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by scalar_tac) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 dropping h_v0 h_v6 hinv7 s7 v0 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s8 e_v8 (by rw [he_v8]; rfl) h_a1 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v7 dropping h_a1 he_v8 hinv8 e_v8 s8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by scalar_tac) hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v7 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v8 v9 _ _ hinv10 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v7 dropping h_v8 h_v9 hinv10 s10 v8 v9
  store_step with Store.apply_rep s11 v7 v10 _ _ hinv11 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying dropping h_v10 h_v7 hinv11 s11 v10 v7
  case_done hinv12 hG with h_v11 in EoCases.__eo_prog_bv_ashr_zero.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ashr_zero` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dashr_2dzero.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ashr_zero x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ashr_zero.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ashr_zero
  unfold EoCases.__eo_prog_bv_ashr_zero.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dashr_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dashr_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ashr_zero x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dashr_2dzero.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dashr_2dzero
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dashr_2dzero_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ashr_zero.case_0

theorem eo__24eo_5fprog_5fbv_2dashr_2dzero_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dashr_2dzero.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dashr_2dzero
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dashr_2dzero s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ashr_zero x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dashr_2dzero_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_bitwise_slicing.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_bitwise_slicing.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_bitwise_slicing.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_bitwise_slicing.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_bitwise_slicing.case_0
  store_step with ih.eo__24bv_5fmk_5fbitwise_5fslicing s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  have h_req_v11 := (show requires_0_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing s2 v7 v2 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same v7 v2 with h_v7 h_v2 using hinv2 hG
    req_stuck h_v7 as hq_v7 using hinv2 hG
    store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
    store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v5 h_v8 hinv3 s3 v5 v8
    store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v2 h_v9 hinv4 s4 v2 v9
    req_done hinv5 hG with h_v10 using hq_v7)
  store_step with h_req_v11 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_req_v11 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv6 hG with h_v11 in EoCases.__eo_prog_bv_bitwise_slicing.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__eo_prog_bv_bitwise_slicing` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dbitwise_2dslicing.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_bitwise_slicing x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_bitwise_slicing.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_bitwise_slicing
  unfold EoCases.__eo_prog_bv_bitwise_slicing.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_bitwise_slicing x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dbitwise_2dslicing.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_bitwise_slicing.case_0

theorem eo__24eo_5fprog_5fbv_2dbitwise_2dslicing_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dbitwise_2dslicing.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dbitwise_2dslicing
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_bitwise_slicing x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dbitwise_2dslicing_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_commutative_add.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_commutative_add.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dadd
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvadd.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_bvadd.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with CtorSpec.eo_bvadd.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v4 dropping hinv5 s5
  store_step with ih.eo__24eo_5ftypeof s6 a0 _ hinv6 h64 (hG.rem hrem) h_a0 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v4 h_v5 dropping hinv6 s6
  store_step with ih.eo__24eo_5fnil s7 v5 v6 _ _ hinv7 h64 (hG.rem hrem) h_v5 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v4 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_mk_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v4 h_v7 hinv8 s8 v4 v7
  store_step with Store.apply_mk_rep s9 v2 v8 _ _ hinv9 h64 h_v2 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v8 hinv9 s9 v2 v8
  store_step with Store.apply_mk_rep s10 v0 v9 _ _ hinv10 h64 h_v0 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v9 hinv10 s10 v0 v9
  store_step with CtorSpec.eo_bvadd.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a1 _ _ hinv12 h64 h_v11 h_a1 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v10 dropping h_v11 hinv12 s12 v11
  store_step with CtorSpec.eo_bvadd.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v10 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v13 a0 _ _ hinv14 h64 h_v13 h_a0 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_v10 h_v12 dropping h_a0 h_v13 hinv14 s14 v13
  store_step with CtorSpec.eo_bvadd.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_v10 h_v12 h_v14 dropping hinv15 s15
  store_step with ih.eo__24eo_5ftypeof s16 a1 _ hinv16 h64 (hG.rem hrem) h_a1 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v10 h_v12 h_v14 h_v15 dropping h_a1 hinv16 s16
  store_step with ih.eo__24eo_5fnil s17 v15 v16 _ _ hinv17 h64 (hG.rem hrem) h_v15 h_v16 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v10 h_v12 h_v14 dropping h_v15 h_v16 hinv17 s17 v15 v16
  store_step with Store.apply_mk_rep s18 v14 v17 _ _ hinv18 h64 h_v14 h_v17 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v10 h_v12 dropping h_v14 h_v17 hinv18 s18 v14 v17
  store_step with Store.apply_mk_rep s19 v12 v18 _ _ hinv19 h64 h_v12 h_v18 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v10 dropping h_v12 h_v18 hinv19 s19 v12 v18
  store_step with Store.apply_mk_rep s20 v10 v19 _ _ hinv20 h64 h_v10 h_v19 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying dropping h_v10 h_v19 hinv20 s20 v10 v19
  case_done hinv21 hG with h_v20 in EoCases.__eo_prog_bv_commutative_add.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_commutative_add` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dcommutative_2dadd.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_commutative_add x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_commutative_add.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_commutative_add
  unfold EoCases.__eo_prog_bv_commutative_add.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dcommutative_2dadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dcommutative_2dadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_commutative_add x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dcommutative_2dadd.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dcommutative_2dadd
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dadd_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_commutative_add.case_0

theorem eo__24eo_5fprog_5fbv_2dcommutative_2dadd_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dcommutative_2dadd.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dcommutative_2dadd
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dcommutative_2dadd s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_commutative_add x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dcommutative_2dadd_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_commutative_comp.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_commutative_comp.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvcomp.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_bvcomp.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v4 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v4 h_v7 hinv8 s8 v4 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bv_commutative_comp.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_commutative_comp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dcommutative_2dcomp.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_commutative_comp x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_commutative_comp.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_commutative_comp
  unfold EoCases.__eo_prog_bv_commutative_comp.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_commutative_comp x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dcommutative_2dcomp.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_commutative_comp.case_0

theorem eo__24eo_5fprog_5fbv_2dcommutative_2dcomp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dcommutative_2dcomp.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dcommutative_2dcomp
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_commutative_comp x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dcommutative_2dcomp_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dxor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dxor s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_commutative_xor.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_commutative_xor.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dxor
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvxor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_bvxor.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v4 dropping hinv5 s5
  store_step with ih.eo__24eo_5ftypeof s6 a0 _ hinv6 h64 (hG.rem hrem) h_a0 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v4 h_v5 dropping hinv6 s6
  store_step with ih.eo__24eo_5fnil s7 v5 v6 _ _ hinv7 h64 (hG.rem hrem) h_v5 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v4 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_mk_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v4 h_v7 hinv8 s8 v4 v7
  store_step with Store.apply_mk_rep s9 v2 v8 _ _ hinv9 h64 h_v2 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v8 hinv9 s9 v2 v8
  store_step with Store.apply_mk_rep s10 v0 v9 _ _ hinv10 h64 h_v0 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v9 hinv10 s10 v0 v9
  store_step with CtorSpec.eo_bvxor.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a1 _ _ hinv12 h64 h_v11 h_a1 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v10 dropping h_v11 hinv12 s12 v11
  store_step with CtorSpec.eo_bvxor.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v10 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v13 a0 _ _ hinv14 h64 h_v13 h_a0 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_v10 h_v12 dropping h_a0 h_v13 hinv14 s14 v13
  store_step with CtorSpec.eo_bvxor.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_v10 h_v12 h_v14 dropping hinv15 s15
  store_step with ih.eo__24eo_5ftypeof s16 a1 _ hinv16 h64 (hG.rem hrem) h_a1 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v10 h_v12 h_v14 h_v15 dropping h_a1 hinv16 s16
  store_step with ih.eo__24eo_5fnil s17 v15 v16 _ _ hinv17 h64 (hG.rem hrem) h_v15 h_v16 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v10 h_v12 h_v14 dropping h_v15 h_v16 hinv17 s17 v15 v16
  store_step with Store.apply_mk_rep s18 v14 v17 _ _ hinv18 h64 h_v14 h_v17 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v10 h_v12 dropping h_v14 h_v17 hinv18 s18 v14 v17
  store_step with Store.apply_mk_rep s19 v12 v18 _ _ hinv19 h64 h_v12 h_v18 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v10 dropping h_v12 h_v18 hinv19 s19 v12 v18
  store_step with Store.apply_mk_rep s20 v10 v19 _ _ hinv20 h64 h_v10 h_v19 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying dropping h_v10 h_v19 hinv20 s20 v10 v19
  case_done hinv21 hG with h_v20 in EoCases.__eo_prog_bv_commutative_xor.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_commutative_xor` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dcommutative_2dxor.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_commutative_xor x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_commutative_xor.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_commutative_xor
  unfold EoCases.__eo_prog_bv_commutative_xor.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dcommutative_2dxor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dcommutative_2dxor s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_commutative_xor x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dcommutative_2dxor.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dcommutative_2dxor
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dcommutative_2dxor_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_commutative_xor.case_0

theorem eo__24eo_5fprog_5fbv_2dcommutative_2dxor_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dcommutative_2dxor.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dcommutative_2dxor
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dcommutative_2dxor s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_commutative_xor x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dcommutative_2dxor_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dcomp_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dcomp_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_comp_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_comp_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dcomp_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvcomp.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_ite.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v5 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by scalar_tac) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v9 dropping hinv10 s10
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v11 (by rw [he_v11]; rfl) h_v10 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 h_v9 dropping h_v10 he_v11 hinv11 e_v11 s11 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 1#u32 (1) (by scalar_tac) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v4 h_v9 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v9 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v9 v13 _ _ hinv14 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 dropping h_v13 h_v9 hinv14 s14 v13 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 1#u32 (1) (by scalar_tac) hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 h_v14 dropping hinv15 s15
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v16 (by rw [he_v16]; rfl) h_v15 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v4 h_v14 dropping h_v15 he_v16 hinv16 e_v16 s16 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v4 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v4 h_v14 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v14 v18 _ _ hinv19 h64 h_v14 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v4 dropping h_v14 h_v18 hinv19 s19 v14 v18
  store_step with Store.apply_rep s20 v4 v19 _ _ hinv20 h64 h_v4 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying dropping h_v19 h_v4 hinv20 s20 v19 v4
  case_done hinv21 hG with h_v20 in EoCases.__eo_prog_bv_comp_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_comp_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dcomp_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_comp_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_comp_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_comp_eliminate
  unfold EoCases.__eo_prog_bv_comp_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dcomp_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dcomp_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_comp_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dcomp_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dcomp_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dcomp_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_comp_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dcomp_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dcomp_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dcomp_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dcomp_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_comp_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dcomp_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_concat_extract_merge.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_concat_extract_merge.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_same v7 a5 with h_v7 h_a5 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_same v14 a4 with h_v14 h_a4 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  store_step with CtorSpec.eo__2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by scalar_tac) hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v18 h_v21 dropping h_v20 h_v22 hinv3 s3 v20 v22
  pat_same v21 v23 with h_v21 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v18 dropping h_v21 h_v23 hinv4 s4 v21 v23
  pat_same v18 v24 with h_v18 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_concat_extract_merge.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v18 h_v24 hinv5 s5 v18 v24
  store_step with CtorSpec.eo_concat.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v25 dropping hinv6 s6
  store_step with CtorSpec.eo_concat.constant s7 hinv7 h64 as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v25 h_v26 dropping hinv7 s7
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo_extract.construct s8 e_v28 (by rw [he_v28]; rfl) h_a6 h_a5 hinv8 h64 as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v25 h_v26 h_v27 dropping h_a5 he_v28 hinv8 e_v28 s8
  store_step with Store.apply_rep s9 v28 a1 _ _ hinv9 h64 h_v28 h_a1 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v25 h_v26 h_v27 dropping h_v28 hinv9 s9 v28
  store_step with Store.apply_rep s10 v27 v29 _ _ hinv10 h64 h_v27 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v25 h_v26 dropping h_v27 h_v29 hinv10 s10 v27 v29
  store_step with CtorSpec.eo_concat.constant s11 hinv11 h64 as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v25 h_v26 h_v30 dropping hinv11 s11
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo_extract.construct s12 e_v32 (by rw [he_v32]; rfl) h_a4 h_a3 hinv12 h64 as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v26 h_v30 h_v31 dropping h_a4 he_v32 hinv12 e_v32 s12
  store_step with Store.apply_rep s13 v32 a1 _ _ hinv13 h64 h_v32 h_a1 (by ns_tac) (by ns_tac) as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v26 h_v30 h_v31 dropping h_v32 hinv13 s13 v32
  store_step with Store.apply_rep s14 v31 v33 _ _ hinv14 h64 h_v31 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v26 h_v30 dropping h_v31 h_v33 hinv14 s14 v31 v33
  store_step with Store.apply_rep s15 v34 a2 _ _ hinv15 h64 h_v34 h_a2 (by ns_tac) (by ns_tac) as ⟨v35, s16, hinv16, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v26 h_v30 dropping h_v34 hinv15 s15 v34
  store_step with Store.apply_rep s16 v30 v35 _ _ hinv16 h64 h_v30 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s17, hinv17, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v26 dropping h_v30 h_v35 hinv16 s16 v30 v35
  step as ⟨e_v37, he_v37⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s17 e_v37 (by rw [he_v37]; rfl) h_v26 h_a0 h_v36 hinv17 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v37, s18, hinv18, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 dropping h_v26 h_v36 he_v37 hinv17 e_v37 s17 v26 v36
  store_step with Store.apply_mk_rep s18 v25 v37 _ _ hinv18 h64 h_v25 h_v37 as ⟨v38, s19, hinv19, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 dropping h_v25 h_v37 hinv18 s18 v25 v37
  store_step with CtorSpec.eo_concat.constant s19 hinv19 h64 as ⟨v39, s20, hinv20, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v38 dropping hinv19 s19
  store_step with CtorSpec.eo_concat.constant s20 hinv20 h64 as ⟨v40, s21, hinv21, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v38 h_v39 dropping hinv20 s20
  store_step with CtorSpec.eo_concat.constant s21 hinv21 h64 as ⟨v41, s22, hinv22, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v38 h_v39 h_v40 dropping hinv21 s21
  step as ⟨e_v42, he_v42⟩
  store_step with CtorSpec.eo_extract.construct s22 e_v42 (by rw [he_v42]; rfl) h_a6 h_a3 hinv22 h64 as ⟨v42, s23, hinv23, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_v38 h_v39 h_v40 h_v41 dropping h_a3 h_a6 he_v42 hinv22 e_v42 s22
  store_step with Store.apply_rep s23 v42 a1 _ _ hinv23 h64 h_v42 h_a1 (by ns_tac) (by ns_tac) as ⟨v43, s24, hinv24, h_v43⟩ growing hG carrying h_a0 h_a2 h_v38 h_v39 h_v40 h_v41 dropping h_a1 h_v42 hinv23 s23 v42
  store_step with Store.apply_rep s24 v41 v43 _ _ hinv24 h64 h_v41 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s25, hinv25, h_v44⟩ growing hG carrying h_a0 h_a2 h_v38 h_v39 h_v40 dropping h_v41 h_v43 hinv24 s24 v41 v43
  store_step with Store.apply_rep s25 v44 a2 _ _ hinv25 h64 h_v44 h_a2 (by ns_tac) (by ns_tac) as ⟨v45, s26, hinv26, h_v45⟩ growing hG carrying h_a0 h_v38 h_v39 h_v40 dropping h_a2 h_v44 hinv25 s25 v44
  step as ⟨e_v46, he_v46⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s26 e_v46 (by rw [he_v46]; rfl) h_v40 h_a0 h_v45 hinv26 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v46, s27, hinv27, h_v46⟩ growing hG carrying h_v38 h_v39 dropping h_a0 h_v40 h_v45 he_v46 hinv26 e_v46 s26 v40 v45
  step as ⟨e_v47, he_v47⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s27 e_v47 (by rw [he_v47]; rfl) h_v39 h_v46 hinv27 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v47, s28, hinv28, h_v47⟩ growing hG carrying h_v38 dropping h_v39 h_v46 he_v47 hinv27 e_v47 s27 v39 v46
  store_step with Store.apply_mk_rep s28 v38 v47 _ _ hinv28 h64 h_v38 h_v47 as ⟨v48, s29, hinv29, h_v48⟩ growing hG carrying dropping h_v38 h_v47 hinv28 s28 v38 v47
  case_done hinv29 hG with h_v48 in EoCases.__eo_prog_bv_concat_extract_merge.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21

/-- logos's `__eo_prog_bv_concat_extract_merge` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_bv_concat_extract_merge x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_concat_extract_merge.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_concat_extract_merge
  unfold EoCases.__eo_prog_bv_concat_extract_merge.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_concat_extract_merge x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_bv_concat_extract_merge.case_0

theorem eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_bv_concat_extract_merge x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_concat_merge_const.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_concat_merge_const.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_same v7 a5 with h_v7 h_a5 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  store_step with CtorSpec.eo__2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  pat_same v21 a4 with h_v21 h_a4 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by scalar_tac) hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v18 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v18 v23 with h_v18 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_concat_merge_const.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v18 h_v23 hinv4 s4 v18 v23
  store_step with CtorSpec.eo_concat.constant s5 hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v24 dropping hinv5 s5
  store_step with CtorSpec.eo_concat.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 dropping hinv6 s6
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s7 e_v27 (by rw [he_v27]; rfl) h_a2 hinv7 h64 as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v26 dropping h_a2 he_v27 hinv7 e_v27 s7
  store_step with Store.apply_rep s8 v27 a1 _ _ hinv8 h64 h_v27 h_a1 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v26 dropping h_v27 hinv8 s8 v27
  store_step with Store.apply_rep s9 v26 v28 _ _ hinv9 h64 h_v26 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 dropping h_v26 h_v28 hinv9 s9 v26 v28
  store_step with CtorSpec.eo_concat.constant s10 hinv10 h64 as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v29 dropping hinv10 s10
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v31 (by rw [he_v31]; rfl) h_a4 hinv11 h64 as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v29 h_v30 dropping he_v31 hinv11 e_v31 s11
  store_step with Store.apply_rep s12 v31 a3 _ _ hinv12 h64 h_v31 h_a3 (by ns_tac) (by ns_tac) as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v29 h_v30 dropping h_v31 hinv12 s12 v31
  store_step with Store.apply_rep s13 v30 v32 _ _ hinv13 h64 h_v30 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v29 dropping h_v30 h_v32 hinv13 s13 v30 v32
  store_step with Store.apply_rep s14 v33 a6 _ _ hinv14 h64 h_v33 h_a6 (by ns_tac) (by ns_tac) as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 h_v29 dropping h_v33 hinv14 s14 v33
  store_step with Store.apply_rep s15 v29 v34 _ _ hinv15 h64 h_v29 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s16, hinv16, h_v35⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 h_v25 dropping h_v29 h_v34 hinv15 s15 v29 v34
  step as ⟨e_v36, he_v36⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s16 e_v36 (by rw [he_v36]; rfl) h_v25 h_a0 h_v35 hinv16 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v36, s17, hinv17, h_v36⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v24 dropping h_v25 h_v35 he_v36 hinv16 e_v36 s16 v25 v35
  store_step with Store.apply_mk_rep s17 v24 v36 _ _ hinv17 h64 h_v24 h_v36 as ⟨v37, s18, hinv18, h_v37⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 dropping h_v24 h_v36 hinv17 s17 v24 v36
  store_step with CtorSpec.eo_concat.constant s18 hinv18 h64 as ⟨v38, s19, hinv19, h_v38⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v37 dropping hinv18 s18
  store_step with CtorSpec.eo_concat.constant s19 hinv19 h64 as ⟨v39, s20, hinv20, h_v39⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v37 h_v38 dropping hinv19 s19
  store_step with CtorSpec.eo_concat.constant s20 hinv20 h64 as ⟨v40, s21, hinv21, h_v40⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a5 h_a6 h_v37 h_v38 h_v39 dropping hinv20 s20
  step as ⟨e_v41, he_v41⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s21 e_v41 (by rw [he_v41]; rfl) h_a5 hinv21 h64 as ⟨v41, s22, hinv22, h_v41⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 dropping h_a5 he_v41 hinv21 e_v41 s21
  store_step with CtorSpec.eo__2b.constant s22 hinv22 h64 as ⟨v42, s23, hinv23, h_v42⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 dropping hinv22 s22
  store_step with CtorSpec.eo__2a.constant s23 hinv23 h64 as ⟨v43, s24, hinv24, h_v43⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 dropping hinv23 s23
  store_step with Store.apply_rep s24 v43 a1 _ _ hinv24 h64 h_v43 h_a1 (by ns_tac) (by ns_tac) as ⟨v44, s25, hinv25, h_v44⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 dropping h_a1 h_v43 hinv24 s24 v43
  store_step with CtorSpec.eo__2a.constant s25 hinv25 h64 as ⟨v45, s26, hinv26, h_v45⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 h_v44 dropping hinv25 s25
  store_step with CtorSpec.eo_int_2epow2.constant s26 hinv26 h64 as ⟨v46, s27, hinv27, h_v46⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 h_v44 h_v45 dropping hinv26 s26
  store_step with Store.apply_rep s27 v46 a4 _ _ hinv27 h64 h_v46 h_a4 (by ns_tac) (by ns_tac) as ⟨v47, s28, hinv28, h_v47⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 h_v44 h_v45 dropping h_v46 hinv27 s27 v46
  store_step with Store.apply_rep s28 v45 v47 _ _ hinv28 h64 h_v45 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s29, hinv29, h_v48⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 h_v44 dropping h_v45 h_v47 hinv28 s28 v45 v47
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 1#u32 (1) (by scalar_tac) hinv29 h64 as ⟨v49, s30, hinv30, h_v49⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 h_v44 h_v48 dropping hinv29 s29
  store_step with Store.apply_rep s30 v48 v49 _ _ hinv30 h64 h_v48 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s31, hinv31, h_v50⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 h_v44 dropping h_v48 h_v49 hinv30 s30 v48 v49
  store_step with Store.apply_rep s31 v44 v50 _ _ hinv31 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s32, hinv32, h_v51⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v42 dropping h_v44 h_v50 hinv31 s31 v44 v50
  store_step with Store.apply_rep s32 v42 v51 _ _ hinv32 h64 h_v42 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s33, hinv33, h_v52⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 dropping h_v42 h_v51 hinv32 s32 v42 v51
  store_step with CtorSpec.eo__2b.constant s33 hinv33 h64 as ⟨v53, s34, hinv34, h_v53⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 dropping hinv33 s33
  store_step with CtorSpec.eo_mod.constant s34 hinv34 h64 as ⟨v54, s35, hinv35, h_v54⟩ growing hG carrying h_a0 h_a3 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 h_v53 dropping hinv34 s34
  store_step with Store.apply_rep s35 v54 a3 _ _ hinv35 h64 h_v54 h_a3 (by ns_tac) (by ns_tac) as ⟨v55, s36, hinv36, h_v55⟩ growing hG carrying h_a0 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 h_v53 dropping h_a3 h_v54 hinv35 s35 v54
  store_step with CtorSpec.eo_int_2epow2.constant s36 hinv36 h64 as ⟨v56, s37, hinv37, h_v56⟩ growing hG carrying h_a0 h_a4 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 h_v53 h_v55 dropping hinv36 s36
  store_step with Store.apply_rep s37 v56 a4 _ _ hinv37 h64 h_v56 h_a4 (by ns_tac) (by ns_tac) as ⟨v57, s38, hinv38, h_v57⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 h_v53 h_v55 dropping h_a4 h_v56 hinv37 s37 v56
  store_step with Store.apply_rep s38 v55 v57 _ _ hinv38 h64 h_v55 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s39, hinv39, h_v58⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 h_v53 dropping h_v55 h_v57 hinv38 s38 v55 v57
  store_step with Store.apply_rep s39 v53 v58 _ _ hinv39 h64 h_v53 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s40, hinv40, h_v59⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 dropping h_v53 h_v58 hinv39 s39 v53 v58
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v60, s41, hinv41, h_v60⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 h_v59 dropping hinv40 s40
  store_step with Store.apply_rep s41 v59 v60 _ _ hinv41 h64 h_v59 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s42, hinv42, h_v61⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 h_v52 dropping h_v59 h_v60 hinv41 s41 v59 v60
  store_step with Store.apply_rep s42 v52 v61 _ _ hinv42 h64 h_v52 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s43, hinv43, h_v62⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 h_v41 dropping h_v52 h_v61 hinv42 s42 v52 v61
  store_step with Store.apply_rep s43 v41 v62 _ _ hinv43 h64 h_v41 h_v62 (by ns_tac) (by ns_tac) as ⟨v63, s44, hinv44, h_v63⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v62 hinv43 s43 v41 v62
  store_step with Store.apply_rep s44 v40 v63 _ _ hinv44 h64 h_v40 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s45, hinv45, h_v64⟩ growing hG carrying h_a0 h_a6 h_v37 h_v38 h_v39 dropping h_v40 h_v63 hinv44 s44 v40 v63
  store_step with Store.apply_rep s45 v64 a6 _ _ hinv45 h64 h_v64 h_a6 (by ns_tac) (by ns_tac) as ⟨v65, s46, hinv46, h_v65⟩ growing hG carrying h_a0 h_v37 h_v38 h_v39 dropping h_a6 h_v64 hinv45 s45 v64
  step as ⟨e_v66, he_v66⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s46 e_v66 (by rw [he_v66]; rfl) h_v39 h_a0 h_v65 hinv46 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v66, s47, hinv47, h_v66⟩ growing hG carrying h_v37 h_v38 dropping h_a0 h_v39 h_v65 he_v66 hinv46 e_v66 s46 v39 v65
  step as ⟨e_v67, he_v67⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s47 e_v67 (by rw [he_v67]; rfl) h_v38 h_v66 hinv47 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v67, s48, hinv48, h_v67⟩ growing hG carrying h_v37 dropping h_v38 h_v66 he_v67 hinv47 e_v67 s47 v38 v66
  store_step with Store.apply_mk_rep s48 v37 v67 _ _ hinv48 h64 h_v37 h_v67 as ⟨v68, s49, hinv49, h_v68⟩ growing hG carrying dropping h_v37 h_v67 hinv48 s48 v37 v67
  case_done hinv49 hG with h_v68 in EoCases.__eo_prog_bv_concat_merge_const.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21

/-- logos's `__eo_prog_bv_concat_merge_const` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_bv_concat_merge_const x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_concat_merge_const.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_concat_merge_const
  unfold EoCases.__eo_prog_bv_concat_merge_const.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_concat_merge_const x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_bv_concat_merge_const.case_0

theorem eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_bv_concat_merge_const x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dconcat_2dmerge_2dconst_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_eq_extract_elim2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_eq_extract_elim2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_same v7 a3 with h_v7 h_a3 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by scalar_tac) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v25 h_v27 h_v28 dropping h_a6 h_v11 h_v20 h_v22 h_v24 hinv4 s4 v11 v20 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_same v28 a4 with h_v28 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__2b.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_same v35 a2 with h_v35 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v38 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__2b.constant s6 hinv6 h64 as ⟨v43, s7, hinv7, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v39 h_v41 h_v42 dropping h_v32 h_v34 h_v35 h_v36 h_v38 hinv6 s6 v32 v34 v35 v36 v38
  pat_same v41 v43 with h_v41 h_v43 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by scalar_tac) hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v39 h_v42 dropping h_v41 h_v43 hinv7 s7 v41 v43
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by scalar_tac) hinv8 h64 as ⟨v45, s9, hinv9, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v39 dropping h_v42 h_v44 hinv8 s8 v42 v44
  pat_same v39 v45 with h_v39 h_v45 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v47, x_v47, h_v47⟩ else hinv9 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v47 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v49 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v50 h_v52 h_v53 dropping h_a7 h_v39 h_v45 h_v47 h_v49 hinv9 s9 v39 v45 v47 v49
  pat_same v52 v54 with h_v52 h_v54 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_unapply h_v56 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__3e.constant s10 hinv10 h64 as ⟨v61, s11, hinv11, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v50 h_v57 h_v59 h_v60 dropping h_v52 h_v53 h_v54 h_v56 hinv10 s10 v52 v53 v54 v56
  pat_same v59 v61 with h_v59 h_v61 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_same v60 a3 with h_v60 h_a3 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  pat_same v57 a2 with h_v57 h_a2 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with Store.literal_boolean_spec s11 true hinv11 h64 as ⟨v62, s12, hinv12, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v50 dropping h_v57 h_v59 h_v60 h_v61 hinv11 s11 v57 v59 v60 v61
  pat_same v50 v62 with h_v50 h_v62 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v63, s13, hinv13, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v50 h_v62 hinv12 s12 v50 v62
  store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v64, s14, hinv14, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 dropping hinv13 s13
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by scalar_tac) hinv14 h64 as ⟨v65, s15, hinv15, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v64 dropping hinv14 s14
  step as ⟨e_v66, he_v66⟩
  store_step with CtorSpec.eo_extract.construct s15 e_v66 (by rw [he_v66]; rfl) h_a2 h_v65 hinv15 h64 as ⟨v66, s16, hinv16, h_v66⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v63 h_v64 dropping h_a2 h_v65 he_v66 hinv15 e_v66 s15 v65
  store_step with Store.apply_rep s16 v66 a0 _ _ hinv16 h64 h_v66 h_a0 (by ns_tac) (by ns_tac) as ⟨v67, s17, hinv17, h_v67⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v63 h_v64 dropping h_v66 hinv16 s16 v66
  store_step with Store.apply_rep s17 v64 v67 _ _ hinv17 h64 h_v64 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s18, hinv18, h_v68⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v63 dropping h_v64 h_v67 hinv17 s17 v64 v67
  store_step with Store.apply_rep s18 v68 a1 _ _ hinv18 h64 h_v68 h_a1 (by ns_tac) (by ns_tac) as ⟨v69, s19, hinv19, h_v69⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v63 dropping h_v68 hinv18 s18 v68
  store_step with Store.apply_rep s19 v63 v69 _ _ hinv19 h64 h_v63 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s20, hinv20, h_v70⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_v63 h_v69 hinv19 s19 v63 v69
  store_step with CtorSpec.eo__3d.constant s20 hinv20 h64 as ⟨v71, s21, hinv21, h_v71⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v70 dropping hinv20 s20
  store_step with Store.apply_rep s21 v71 a0 _ _ hinv21 h64 h_v71 h_a0 (by ns_tac) (by ns_tac) as ⟨v72, s22, hinv22, h_v72⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v70 dropping h_v71 hinv21 s21 v71
  store_step with CtorSpec.eo_concat.constant s22 hinv22 h64 as ⟨v73, s23, hinv23, h_v73⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v70 h_v72 dropping hinv22 s22
  step as ⟨e_v74, he_v74⟩
  store_step with CtorSpec.eo_extract.construct s23 e_v74 (by rw [he_v74]; rfl) h_a3 h_a4 hinv23 h64 as ⟨v74, s24, hinv24, h_v74⟩ growing hG carrying h_a0 h_a1 h_v70 h_v72 h_v73 dropping h_a3 h_a4 he_v74 hinv23 e_v74 s23
  store_step with Store.apply_rep s24 v74 a0 _ _ hinv24 h64 h_v74 h_a0 (by ns_tac) (by ns_tac) as ⟨v75, s25, hinv25, h_v75⟩ growing hG carrying h_a1 h_v70 h_v72 h_v73 dropping h_a0 h_v74 hinv24 s24 v74
  store_step with Store.apply_rep s25 v73 v75 _ _ hinv25 h64 h_v73 h_v75 (by ns_tac) (by ns_tac) as ⟨v76, s26, hinv26, h_v76⟩ growing hG carrying h_a1 h_v70 h_v72 dropping h_v73 h_v75 hinv25 s25 v73 v75
  store_step with CtorSpec.eo_concat.constant s26 hinv26 h64 as ⟨v77, s27, hinv27, h_v77⟩ growing hG carrying h_a1 h_v70 h_v72 h_v76 dropping hinv26 s26
  store_step with Store.apply_rep s27 v77 a1 _ _ hinv27 h64 h_v77 h_a1 (by ns_tac) (by ns_tac) as ⟨v78, s28, hinv28, h_v78⟩ growing hG carrying h_v70 h_v72 h_v76 dropping h_a1 h_v77 hinv27 s27 v77
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v79, s29, hinv29, h_v79⟩ growing hG carrying h_v70 h_v72 h_v76 h_v78 dropping hinv28 s28
  store_step with Store.apply_rep s29 v78 v79 _ _ hinv29 h64 h_v78 h_v79 (by ns_tac) (by ns_tac) as ⟨v80, s30, hinv30, h_v80⟩ growing hG carrying h_v70 h_v72 h_v76 dropping h_v78 h_v79 hinv29 s29 v78 v79
  store_step with Store.apply_rep s30 v76 v80 _ _ hinv30 h64 h_v76 h_v80 (by ns_tac) (by ns_tac) as ⟨v81, s31, hinv31, h_v81⟩ growing hG carrying h_v70 h_v72 dropping h_v76 h_v80 hinv30 s30 v76 v80
  store_step with Store.apply_rep s31 v72 v81 _ _ hinv31 h64 h_v72 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s32, hinv32, h_v82⟩ growing hG carrying h_v70 dropping h_v72 h_v81 hinv31 s31 v72 v81
  store_step with Store.apply_rep s32 v70 v82 _ _ hinv32 h64 h_v70 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s33, hinv33, h_v83⟩ growing hG carrying dropping h_v70 h_v82 hinv32 s32 v70 v82
  case_done hinv33 hG with h_v83 in EoCases.__eo_prog_bv_eq_extract_elim2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v41 hn_v42 hn_v49 hn_v50 hn_v52 hn_v53 hn_v56 hn_v57 hn_v59 hn_v60

/-- logos's `__eo_prog_bv_eq_extract_elim2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_bv_eq_extract_elim2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_eq_extract_elim2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_eq_extract_elim2
  unfold EoCases.__eo_prog_bv_eq_extract_elim2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_eq_extract_elim2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_eq_extract_elim2.case_0

theorem eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_bv_eq_extract_elim2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_eq_extract_elim3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_eq_extract_elim3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_same v7 a3 with h_v7 h_a3 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by scalar_tac) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v25 h_v27 h_v28 dropping h_a6 h_v11 h_v20 h_v22 h_v24 hinv4 s4 v11 v20 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_same v28 a4 with h_v28 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__2d.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_same v35 a2 with h_v35 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by scalar_tac) hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v32 dropping h_v34 h_v35 h_v36 hinv6 s6 v34 v35 v36
  pat_same v32 v37 with h_v32 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v39, x_v39, h_v39⟩ else hinv7 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v39 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v46, s8, hinv8, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v42 h_v44 h_v45 dropping h_a7 h_v32 h_v37 h_v39 h_v41 hinv7 s7 v32 v37 v39 v41
  pat_same v44 v46 with h_v44 h_v46 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v45 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_unapply h_v48 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__3e.constant s8 hinv8 h64 as ⟨v53, s9, hinv9, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v42 h_v49 h_v51 h_v52 dropping h_v44 h_v45 h_v46 h_v48 hinv8 s8 v44 v45 v46 v48
  pat_same v51 v53 with h_v51 h_v53 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  pat_same v52 a2 with h_v52 h_a2 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by scalar_tac) hinv9 h64 as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v42 h_v49 dropping h_v51 h_v52 h_v53 hinv9 s9 v51 v52 v53
  pat_same v49 v54 with h_v49 h_v54 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v42 dropping h_v49 h_v54 hinv10 s10 v49 v54
  pat_same v42 v55 with h_v42 h_v55 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v56, s12, hinv12, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v42 h_v55 hinv11 s11 v42 v55
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v57, s13, hinv13, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v56 dropping hinv12 s12
  step as ⟨e_v58, he_v58⟩
  store_step with CtorSpec.eo_extract.construct s13 e_v58 (by rw [he_v58]; rfl) h_a3 h_a2 hinv13 h64 as ⟨v58, s14, hinv14, h_v58⟩ growing hG carrying h_a0 h_a1 h_a4 h_v56 h_v57 dropping h_a2 h_a3 he_v58 hinv13 e_v58 s13
  store_step with Store.apply_rep s14 v58 a0 _ _ hinv14 h64 h_v58 h_a0 (by ns_tac) (by ns_tac) as ⟨v59, s15, hinv15, h_v59⟩ growing hG carrying h_a0 h_a1 h_a4 h_v56 h_v57 dropping h_v58 hinv14 s14 v58
  store_step with Store.apply_rep s15 v57 v59 _ _ hinv15 h64 h_v57 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s16, hinv16, h_v60⟩ growing hG carrying h_a0 h_a1 h_a4 h_v56 dropping h_v57 h_v59 hinv15 s15 v57 v59
  store_step with Store.apply_rep s16 v60 a1 _ _ hinv16 h64 h_v60 h_a1 (by ns_tac) (by ns_tac) as ⟨v61, s17, hinv17, h_v61⟩ growing hG carrying h_a0 h_a1 h_a4 h_v56 dropping h_v60 hinv16 s16 v60
  store_step with Store.apply_rep s17 v56 v61 _ _ hinv17 h64 h_v56 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s18, hinv18, h_v62⟩ growing hG carrying h_a0 h_a1 h_a4 dropping h_v56 h_v61 hinv17 s17 v56 v61
  store_step with CtorSpec.eo__3d.constant s18 hinv18 h64 as ⟨v63, s19, hinv19, h_v63⟩ growing hG carrying h_a0 h_a1 h_a4 h_v62 dropping hinv18 s18
  store_step with Store.apply_rep s19 v63 a0 _ _ hinv19 h64 h_v63 h_a0 (by ns_tac) (by ns_tac) as ⟨v64, s20, hinv20, h_v64⟩ growing hG carrying h_a0 h_a1 h_a4 h_v62 dropping h_v63 hinv19 s19 v63
  store_step with CtorSpec.eo_concat.constant s20 hinv20 h64 as ⟨v65, s21, hinv21, h_v65⟩ growing hG carrying h_a0 h_a1 h_a4 h_v62 h_v64 dropping hinv20 s20
  store_step with Store.apply_rep s21 v65 a1 _ _ hinv21 h64 h_v65 h_a1 (by ns_tac) (by ns_tac) as ⟨v66, s22, hinv22, h_v66⟩ growing hG carrying h_a0 h_a4 h_v62 h_v64 dropping h_a1 h_v65 hinv21 s21 v65
  store_step with CtorSpec.eo_concat.constant s22 hinv22 h64 as ⟨v67, s23, hinv23, h_v67⟩ growing hG carrying h_a0 h_a4 h_v62 h_v64 h_v66 dropping hinv22 s22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by scalar_tac) hinv23 h64 as ⟨v68, s24, hinv24, h_v68⟩ growing hG carrying h_a0 h_a4 h_v62 h_v64 h_v66 h_v67 dropping hinv23 s23
  step as ⟨e_v69, he_v69⟩
  store_step with CtorSpec.eo_extract.construct s24 e_v69 (by rw [he_v69]; rfl) h_a4 h_v68 hinv24 h64 as ⟨v69, s25, hinv25, h_v69⟩ growing hG carrying h_a0 h_v62 h_v64 h_v66 h_v67 dropping h_a4 h_v68 he_v69 hinv24 e_v69 s24 v68
  store_step with Store.apply_rep s25 v69 a0 _ _ hinv25 h64 h_v69 h_a0 (by ns_tac) (by ns_tac) as ⟨v70, s26, hinv26, h_v70⟩ growing hG carrying h_v62 h_v64 h_v66 h_v67 dropping h_a0 h_v69 hinv25 s25 v69
  store_step with Store.apply_rep s26 v67 v70 _ _ hinv26 h64 h_v67 h_v70 (by ns_tac) (by ns_tac) as ⟨v71, s27, hinv27, h_v71⟩ growing hG carrying h_v62 h_v64 h_v66 dropping h_v67 h_v70 hinv26 s26 v67 v70
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s27 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv27 h64 as ⟨v72, s28, hinv28, h_v72⟩ growing hG carrying h_v62 h_v64 h_v66 h_v71 dropping hinv27 s27
  store_step with Store.apply_rep s28 v71 v72 _ _ hinv28 h64 h_v71 h_v72 (by ns_tac) (by ns_tac) as ⟨v73, s29, hinv29, h_v73⟩ growing hG carrying h_v62 h_v64 h_v66 dropping h_v71 h_v72 hinv28 s28 v71 v72
  store_step with Store.apply_rep s29 v66 v73 _ _ hinv29 h64 h_v66 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s30, hinv30, h_v74⟩ growing hG carrying h_v62 h_v64 dropping h_v66 h_v73 hinv29 s29 v66 v73
  store_step with Store.apply_rep s30 v64 v74 _ _ hinv30 h64 h_v64 h_v74 (by ns_tac) (by ns_tac) as ⟨v75, s31, hinv31, h_v75⟩ growing hG carrying h_v62 dropping h_v64 h_v74 hinv30 s30 v64 v74
  store_step with Store.apply_rep s31 v62 v75 _ _ hinv31 h64 h_v62 h_v75 (by ns_tac) (by ns_tac) as ⟨v76, s32, hinv32, h_v76⟩ growing hG carrying dropping h_v62 h_v75 hinv31 s31 v62 v75
  case_done hinv32 hG with h_v76 in EoCases.__eo_prog_bv_eq_extract_elim3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v41 hn_v42 hn_v44 hn_v45 hn_v48 hn_v49 hn_v51 hn_v52

/-- logos's `__eo_prog_bv_eq_extract_elim3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_bv_eq_extract_elim3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_eq_extract_elim3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_eq_extract_elim3
  unfold EoCases.__eo_prog_bv_eq_extract_elim3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_eq_extract_elim3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_eq_extract_elim3.case_0

theorem eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_bv_eq_extract_elim3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
