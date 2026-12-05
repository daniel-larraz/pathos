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

theorem case_0_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_eq_not_solve.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_eq_not_solve.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_bvnot.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v2 v4 _ _ hinv5 h64 h_v2 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 h_v4 hinv5 s5 v2 v4
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v1 v6 _ _ hinv7 h64 h_v1 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v6 hinv7 s7 v1 v6
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v0 h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with CtorSpec.eo_bvnot.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_v0 h_v7 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v0 h_v7 h_v9 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v9 v11 _ _ hinv12 h64 h_v9 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v0 h_v7 dropping h_v11 h_v9 hinv12 s12 v11 v9
  store_step with Store.apply_rep s13 v7 v12 _ _ hinv13 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v0 dropping h_v12 h_v7 hinv13 s13 v12 v7
  store_step with Store.apply_rep s14 v0 v13 _ _ hinv14 h64 h_v0 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v0 h_v13 hinv14 s14 v0 v13
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v14 v15 _ _ hinv16 h64 h_v14 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v14 h_v15 hinv16 s16 v14 v15
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bv_eq_not_solve.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_eq_not_solve` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_eq_not_solve x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_eq_not_solve.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_eq_not_solve
  unfold EoCases.__eo_prog_bv_eq_not_solve.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_eq_not_solve x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_eq_not_solve.case_0

theorem eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_eq_not_solve x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2deq_2dnot_2dsolve_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_eq_xor_solve.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_eq_xor_solve.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_bvxor.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo_bvxor.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 h_v6 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 a0 _ hinv8 h64 (hG.rem hrem) h_a0 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 h_v6 h_v7 dropping hinv8 s8
  store_step with ih.eo__24eo_5fnil s9 v7 v8 _ _ hinv9 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 h_v6 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with Store.apply_mk_rep s10 v6 v9 _ _ hinv10 h64 h_v6 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 dropping h_v6 h_v9 hinv10 s10 v6 v9
  store_step with Store.apply_mk_rep s11 v4 v10 _ _ hinv11 h64 h_v4 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 dropping h_v10 h_v4 hinv11 s11 v10 v4
  store_step with Store.apply_mk_rep s12 v2 v11 _ _ hinv12 h64 h_v2 h_v11 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v11 h_v2 hinv12 s12 v11 v2
  store_step with Store.apply_mk_rep s13 v12 a2 _ _ hinv13 h64 h_v12 h_a2 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v12 hinv13 s13 v12
  store_step with Store.apply_mk_rep s14 v1 v13 _ _ hinv14 h64 h_v1 h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v13 hinv14 s14 v1 v13
  store_step with CtorSpec.eo__3d.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v15 a0 _ _ hinv16 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_v0 h_v14 dropping h_a0 h_v15 hinv16 s16 v15
  store_step with CtorSpec.eo_bvxor.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_v0 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a2 _ _ hinv18 h64 h_v17 h_a2 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a1 h_a2 h_v0 h_v14 h_v16 dropping h_v17 hinv18 s18 v17
  store_step with CtorSpec.eo_bvxor.constant s19 hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a1 h_a2 h_v0 h_v14 h_v16 h_v18 dropping hinv19 s19
  store_step with Store.apply_rep s20 v19 a1 _ _ hinv20 h64 h_v19 h_a1 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_v0 h_v14 h_v16 h_v18 dropping h_a1 h_v19 hinv20 s20 v19
  store_step with CtorSpec.eo_bvxor.constant s21 hinv21 h64 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a2 h_v0 h_v14 h_v16 h_v18 h_v20 dropping hinv21 s21
  store_step with ih.eo__24eo_5ftypeof s22 a2 _ hinv22 h64 (hG.rem hrem) h_a2 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v0 h_v14 h_v16 h_v18 h_v20 h_v21 dropping h_a2 hinv22 s22
  store_step with ih.eo__24eo_5fnil s23 v21 v22 _ _ hinv23 h64 (hG.rem hrem) h_v21 h_v22 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v0 h_v14 h_v16 h_v18 h_v20 dropping h_v21 h_v22 hinv23 s23 v21 v22
  store_step with Store.apply_mk_rep s24 v20 v23 _ _ hinv24 h64 h_v20 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v0 h_v14 h_v16 h_v18 dropping h_v20 h_v23 hinv24 s24 v20 v23
  store_step with Store.apply_mk_rep s25 v18 v24 _ _ hinv25 h64 h_v18 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v0 h_v14 h_v16 dropping h_v18 h_v24 hinv25 s25 v18 v24
  store_step with Store.apply_mk_rep s26 v16 v25 _ _ hinv26 h64 h_v16 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_v0 h_v14 dropping h_v16 h_v25 hinv26 s26 v16 v25
  store_step with Store.apply_mk_rep s27 v14 v26 _ _ hinv27 h64 h_v14 h_v26 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_v0 dropping h_v14 h_v26 hinv27 s27 v14 v26
  store_step with Store.apply_mk_rep s28 v0 v27 _ _ hinv28 h64 h_v0 h_v27 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying dropping h_v0 h_v27 hinv28 s28 v0 v27
  store_step with Store.literal_boolean_spec s29 true hinv29 h64 as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying h_v28 dropping hinv29 s29
  store_step with Store.apply_mk_rep s30 v28 v29 _ _ hinv30 h64 h_v28 h_v29 as ⟨v30, s31, hinv31, h_v30⟩ growing hG carrying dropping h_v28 h_v29 hinv30 s30 v28 v29
  case_done hinv31 hG with h_v30 in EoCases.__eo_prog_bv_eq_xor_solve.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_eq_xor_solve` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bv_eq_xor_solve x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_eq_xor_solve.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_eq_xor_solve
  unfold EoCases.__eo_prog_bv_eq_xor_solve.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_eq_xor_solve x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_eq_xor_solve.case_0

theorem eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bv_eq_xor_solve x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2deq_2dxor_2dsolve_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_concat_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_concat_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  store_step with CtorSpec.eo__3c_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_same v14 a4 with h_v14 h_a4 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v20 h_v4 hinv4 s4 v20 v4
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo_extract.construct s5 e_v22 (by rw [he_v22]; rfl) h_a4 h_a3 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping he_v22 hinv5 e_v22 s5
  store_step with CtorSpec.eo_concat.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping hinv6 s6
  store_step with CtorSpec.eo_concat.constant s7 hinv7 h64 as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v23 dropping hinv7 s7
  store_step with Store.apply_rep s8 v24 a2 _ _ hinv8 h64 h_v24 h_a2 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v21 h_v22 h_v23 dropping h_a2 h_v24 hinv8 s8 v24
  store_step with CtorSpec.eo_concat.constant s9 hinv9 h64 as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v21 h_v22 h_v23 h_v25 dropping hinv9 s9
  store_step with Store.apply_rep s10 v26 a0 _ _ hinv10 h64 h_v26 h_a0 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v21 h_v22 h_v23 h_v25 dropping h_v26 hinv10 s10 v26
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s11 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v21 h_v22 h_v23 h_v25 h_v27 dropping hinv11 s11
  store_step with Store.apply_rep s12 v27 v28 _ _ hinv12 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v21 h_v22 h_v23 h_v25 dropping h_v27 h_v28 hinv12 s12 v27 v28
  store_step with Store.apply_rep s13 v25 v29 _ _ hinv13 h64 h_v25 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v21 h_v22 h_v23 dropping h_v25 h_v29 hinv13 s13 v25 v29
  step as ⟨e_v31, he_v31⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s14 e_v31 (by rw [he_v31]; rfl) h_v23 h_a1 h_v30 hinv14 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a3 h_a4 h_v21 h_v22 dropping h_a1 h_v23 h_v30 he_v31 hinv14 e_v31 s14 v23 v30
  store_step with Store.apply_mk_rep s15 v22 v31 _ _ hinv15 h64 h_v22 h_v31 as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a3 h_a4 h_v21 dropping h_v22 h_v31 hinv15 s15 v22 v31
  store_step with Store.apply_mk_rep s16 v21 v32 _ _ hinv16 h64 h_v21 h_v32 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_a3 h_a4 dropping h_v21 h_v32 hinv16 s16 v21 v32
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo_extract.construct s17 e_v34 (by rw [he_v34]; rfl) h_a4 h_a3 hinv17 h64 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_v33 dropping h_a3 h_a4 he_v34 hinv17 e_v34 s17
  store_step with Store.apply_rep s18 v34 a0 _ _ hinv18 h64 h_v34 h_a0 (by ns_tac) (by ns_tac) as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_v33 dropping h_a0 h_v34 hinv18 s18 v34
  store_step with Store.apply_mk_rep s19 v33 v35 _ _ hinv19 h64 h_v33 h_v35 as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying dropping h_v33 h_v35 hinv19 s19 v33 v35
  case_done hinv20 hG with h_v36 in EoCases.__eo_prog_bv_extract_concat_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_bv_extract_concat_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_extract_concat_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_concat_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_concat_1
  unfold EoCases.__eo_prog_bv_extract_concat_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_concat_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_extract_concat_1.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_concat_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_concat_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_concat_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v25 h_v27 h_v28 dropping h_a8 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v28 a5 with h_v28 h_a5 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__2d.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v35 a4 with h_v35 h_a4 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__40bvsize.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v38 h_v39 dropping h_v32 h_v34 h_v35 h_v36 hinv6 s6 v32 v34 v35 v36
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v39 a0 with h_v39 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v42, x_v42, h_v42⟩ else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v42 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v44 as ⟨v47, v48, x_v47, x_v48, h_v47, h_v48, hn_v47, hn_v48⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v49, s8, hinv8, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v45 h_v47 h_v48 dropping h_a9 h_v38 h_v39 h_v40 h_v42 h_v44 hinv7 s7 v38 v39 v40 v42 v44
  pat_same v47 v49 with h_v47 h_v49 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v48 a6 with h_v48 h_a6 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v45 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v51 as ⟨v54, v55, x_v54, x_v55, h_v54, h_v55, hn_v54, hn_v55⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__2d.constant s8 hinv8 h64 as ⟨v56, s9, hinv9, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v52 h_v54 h_v55 dropping h_v45 h_v47 h_v48 h_v49 h_v51 hinv8 s8 v45 v47 v48 v49 v51
  pat_same v54 v56 with h_v54 h_v56 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v55 a3 with h_v55 h_a3 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_unapply h_v52 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__40bvsize.constant s9 hinv9 h64 as ⟨v60, s10, hinv10, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v58 h_v59 dropping h_v52 h_v54 h_v55 h_v56 hinv9 s9 v52 v54 v55 v56
  pat_same v58 v60 with h_v58 h_v60 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  pat_same v59 a0 with h_v59 h_a0 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_concat_3.case_0
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v61, s11, hinv11, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v58 h_v59 h_v60 hinv10 s10 v58 v59 v60
  step as ⟨e_v62, he_v62⟩
  store_step with CtorSpec.eo_extract.construct s11 e_v62 (by rw [he_v62]; rfl) h_a4 h_a3 hinv11 h64 as ⟨v62, s12, hinv12, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v61 dropping h_a3 h_a4 he_v62 hinv11 e_v62 s11
  store_step with CtorSpec.eo_concat.constant s12 hinv12 h64 as ⟨v63, s13, hinv13, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 dropping hinv12 s12
  store_step with CtorSpec.eo_concat.constant s13 hinv13 h64 as ⟨v64, s14, hinv14, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 dropping hinv13 s13
  store_step with Store.apply_rep s14 v64 a1 _ _ hinv14 h64 h_v64 h_a1 (by ns_tac) (by ns_tac) as ⟨v65, s15, hinv15, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 dropping h_v64 hinv14 s14 v64
  store_step with CtorSpec.eo_concat.constant s15 hinv15 h64 as ⟨v66, s16, hinv16, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 h_v65 dropping hinv15 s15
  store_step with Store.apply_rep s16 v66 a0 _ _ hinv16 h64 h_v66 h_a0 (by ns_tac) (by ns_tac) as ⟨v67, s17, hinv17, h_v67⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 h_v65 dropping h_a0 h_v66 hinv16 s16 v66
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s17 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv17 h64 as ⟨v68, s18, hinv18, h_v68⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 h_v65 h_v67 dropping hinv17 s17
  store_step with Store.apply_rep s18 v67 v68 _ _ hinv18 h64 h_v67 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s19, hinv19, h_v69⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 h_v65 dropping h_v67 h_v68 hinv18 s18 v67 v68
  store_step with Store.apply_rep s19 v65 v69 _ _ hinv19 h64 h_v65 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s20, hinv20, h_v70⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 h_v63 dropping h_v65 h_v69 hinv19 s19 v65 v69
  step as ⟨e_v71, he_v71⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s20 e_v71 (by rw [he_v71]; rfl) h_v63 h_a2 h_v70 hinv20 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v71, s21, hinv21, h_v71⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 h_v61 h_v62 dropping h_v63 h_v70 he_v71 hinv20 e_v71 s20 v63 v70
  store_step with Store.apply_mk_rep s21 v62 v71 _ _ hinv21 h64 h_v62 h_v71 as ⟨v72, s22, hinv22, h_v72⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 h_v61 dropping h_v62 h_v71 hinv21 s21 v62 v71
  store_step with Store.apply_mk_rep s22 v61 v72 _ _ hinv22 h64 h_v61 h_v72 as ⟨v73, s23, hinv23, h_v73⟩ growing hG carrying h_a1 h_a2 h_a5 h_a6 dropping h_v61 h_v72 hinv22 s22 v61 v72
  step as ⟨e_v74, he_v74⟩
  store_step with CtorSpec.eo_extract.construct s23 e_v74 (by rw [he_v74]; rfl) h_a5 h_a6 hinv23 h64 as ⟨v74, s24, hinv24, h_v74⟩ growing hG carrying h_a1 h_a2 h_v73 dropping h_a5 h_a6 he_v74 hinv23 e_v74 s23
  store_step with CtorSpec.eo_concat.constant s24 hinv24 h64 as ⟨v75, s25, hinv25, h_v75⟩ growing hG carrying h_a1 h_a2 h_v73 h_v74 dropping hinv24 s24
  store_step with CtorSpec.eo_concat.constant s25 hinv25 h64 as ⟨v76, s26, hinv26, h_v76⟩ growing hG carrying h_a1 h_a2 h_v73 h_v74 h_v75 dropping hinv25 s25
  store_step with CtorSpec.eo_concat.constant s26 hinv26 h64 as ⟨v77, s27, hinv27, h_v77⟩ growing hG carrying h_a1 h_a2 h_v73 h_v74 h_v75 h_v76 dropping hinv26 s26
  store_step with Store.apply_rep s27 v77 a1 _ _ hinv27 h64 h_v77 h_a1 (by ns_tac) (by ns_tac) as ⟨v78, s28, hinv28, h_v78⟩ growing hG carrying h_a2 h_v73 h_v74 h_v75 h_v76 dropping h_a1 h_v77 hinv27 s27 v77
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v79, s29, hinv29, h_v79⟩ growing hG carrying h_a2 h_v73 h_v74 h_v75 h_v76 h_v78 dropping hinv28 s28
  store_step with Store.apply_rep s29 v78 v79 _ _ hinv29 h64 h_v78 h_v79 (by ns_tac) (by ns_tac) as ⟨v80, s30, hinv30, h_v80⟩ growing hG carrying h_a2 h_v73 h_v74 h_v75 h_v76 dropping h_v78 h_v79 hinv29 s29 v78 v79
  step as ⟨e_v81, he_v81⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s30 e_v81 (by rw [he_v81]; rfl) h_v76 h_a2 h_v80 hinv30 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v81, s31, hinv31, h_v81⟩ growing hG carrying h_v73 h_v74 h_v75 dropping h_a2 h_v76 h_v80 he_v81 hinv30 e_v81 s30 v76 v80
  step as ⟨e_v82, he_v82⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s31 e_v82 (by rw [he_v82]; rfl) h_v75 h_v81 hinv31 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v82, s32, hinv32, h_v82⟩ growing hG carrying h_v73 h_v74 dropping h_v75 h_v81 he_v82 hinv31 e_v82 s31 v75 v81
  store_step with Store.apply_mk_rep s32 v74 v82 _ _ hinv32 h64 h_v74 h_v82 as ⟨v83, s33, hinv33, h_v83⟩ growing hG carrying h_v73 dropping h_v74 h_v82 hinv32 s32 v74 v82
  store_step with Store.apply_mk_rep s33 v73 v83 _ _ hinv33 h64 h_v73 h_v83 as ⟨v84, s34, hinv34, h_v84⟩ growing hG carrying dropping h_v73 h_v83 hinv33 s33 v73 v83
  case_done hinv34 hG with h_v84 in EoCases.__eo_prog_bv_extract_concat_3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v44 hn_v45 hn_v47 hn_v48 hn_v51 hn_v52 hn_v54 hn_v55 hn_v58 hn_v59

/-- logos's `__eo_prog_bv_extract_concat_3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) :
    __eo_prog_bv_extract_concat_3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_concat_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_concat_3
  unfold EoCases.__eo_prog_bv_extract_concat_3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_concat_3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_bv_extract_concat_3.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9
  unfold eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_concat_3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_concat_4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_concat_4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_same v14 a4 with h_v14 h_a4 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo__2d.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo__40bvsize.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo_concat.constant s4 hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v18 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv4 s4 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_same v32 a0 with h_v32 h_a0 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v29 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo_concat.constant s5 hinv5 h64 as ⟨v40, s6, hinv6, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v18 h_v36 h_v38 h_v39 dropping h_v29 h_v31 h_v32 h_v33 h_v35 hinv5 s5 v29 v31 v32 v33 v35
  pat_same v38 v40 with h_v38 h_v40 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_same v39 a1 with h_v39 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_same v36 a2 with h_v36 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_unapply h_v18 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo__40bvsize.constant s6 hinv6 h64 as ⟨v44, s7, hinv7, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v42 h_v43 dropping h_v18 h_v36 h_v38 h_v39 h_v40 hinv6 s6 v18 v36 v38 v39 v40
  pat_same v42 v44 with h_v42 h_v44 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  pat_same v43 a0 with h_v43 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v45, s8, hinv8, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 dropping h_v42 h_v43 h_v44 hinv7 s7 v42 v43 v44
  pat_same v4 v45 with h_v4 h_v45 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_concat_4.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v46, s9, hinv9, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v4 h_v45 hinv8 s8 v4 v45
  step as ⟨e_v47, he_v47⟩
  store_step with CtorSpec.eo_extract.construct s9 e_v47 (by rw [he_v47]; rfl) h_a4 h_a3 hinv9 h64 as ⟨v47, s10, hinv10, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v46 dropping he_v47 hinv9 e_v47 s9
  store_step with CtorSpec.eo_concat.constant s10 hinv10 h64 as ⟨v48, s11, hinv11, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 dropping hinv10 s10
  store_step with Store.apply_rep s11 v48 a0 _ _ hinv11 h64 h_v48 h_a0 (by ns_tac) (by ns_tac) as ⟨v49, s12, hinv12, h_v49⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 dropping h_a0 h_v48 hinv11 s11 v48
  store_step with CtorSpec.eo_concat.constant s12 hinv12 h64 as ⟨v50, s13, hinv13, h_v50⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 h_v49 dropping hinv12 s12
  store_step with CtorSpec.eo_concat.constant s13 hinv13 h64 as ⟨v51, s14, hinv14, h_v51⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 h_v49 h_v50 dropping hinv13 s13
  store_step with Store.apply_rep s14 v51 a1 _ _ hinv14 h64 h_v51 h_a1 (by ns_tac) (by ns_tac) as ⟨v52, s15, hinv15, h_v52⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 h_v49 h_v50 dropping h_v51 hinv14 s14 v51
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s15 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv15 h64 as ⟨v53, s16, hinv16, h_v53⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 h_v49 h_v50 h_v52 dropping hinv15 s15
  store_step with Store.apply_rep s16 v52 v53 _ _ hinv16 h64 h_v52 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s17, hinv17, h_v54⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 h_v49 h_v50 dropping h_v52 h_v53 hinv16 s16 v52 v53
  step as ⟨e_v55, he_v55⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s17 e_v55 (by rw [he_v55]; rfl) h_v50 h_a2 h_v54 hinv17 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v55, s18, hinv18, h_v55⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 h_v49 dropping h_v50 h_v54 he_v55 hinv17 e_v55 s17 v50 v54
  store_step with Store.apply_mk_rep s18 v49 v55 _ _ hinv18 h64 h_v49 h_v55 as ⟨v56, s19, hinv19, h_v56⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 h_v47 dropping h_v49 h_v55 hinv18 s18 v49 v55
  store_step with Store.apply_mk_rep s19 v47 v56 _ _ hinv19 h64 h_v47 h_v56 as ⟨v57, s20, hinv20, h_v57⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v46 dropping h_v47 h_v56 hinv19 s19 v47 v56
  store_step with Store.apply_mk_rep s20 v46 v57 _ _ hinv20 h64 h_v46 h_v57 as ⟨v58, s21, hinv21, h_v58⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 dropping h_v46 h_v57 hinv20 s20 v46 v57
  step as ⟨e_v59, he_v59⟩
  store_step with CtorSpec.eo_extract.construct s21 e_v59 (by rw [he_v59]; rfl) h_a4 h_a3 hinv21 h64 as ⟨v59, s22, hinv22, h_v59⟩ growing hG carrying h_a1 h_a2 h_v58 dropping h_a3 h_a4 he_v59 hinv21 e_v59 s21
  store_step with CtorSpec.eo_concat.constant s22 hinv22 h64 as ⟨v60, s23, hinv23, h_v60⟩ growing hG carrying h_a1 h_a2 h_v58 h_v59 dropping hinv22 s22
  store_step with CtorSpec.eo_concat.constant s23 hinv23 h64 as ⟨v61, s24, hinv24, h_v61⟩ growing hG carrying h_a1 h_a2 h_v58 h_v59 h_v60 dropping hinv23 s23
  store_step with CtorSpec.eo_concat.constant s24 hinv24 h64 as ⟨v62, s25, hinv25, h_v62⟩ growing hG carrying h_a1 h_a2 h_v58 h_v59 h_v60 h_v61 dropping hinv24 s24
  store_step with Store.apply_rep s25 v62 a1 _ _ hinv25 h64 h_v62 h_a1 (by ns_tac) (by ns_tac) as ⟨v63, s26, hinv26, h_v63⟩ growing hG carrying h_a2 h_v58 h_v59 h_v60 h_v61 dropping h_a1 h_v62 hinv25 s25 v62
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s26 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv26 h64 as ⟨v64, s27, hinv27, h_v64⟩ growing hG carrying h_a2 h_v58 h_v59 h_v60 h_v61 h_v63 dropping hinv26 s26
  store_step with Store.apply_rep s27 v63 v64 _ _ hinv27 h64 h_v63 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s28, hinv28, h_v65⟩ growing hG carrying h_a2 h_v58 h_v59 h_v60 h_v61 dropping h_v63 h_v64 hinv27 s27 v63 v64
  step as ⟨e_v66, he_v66⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s28 e_v66 (by rw [he_v66]; rfl) h_v61 h_a2 h_v65 hinv28 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v66, s29, hinv29, h_v66⟩ growing hG carrying h_v58 h_v59 h_v60 dropping h_a2 h_v61 h_v65 he_v66 hinv28 e_v66 s28 v61 v65
  step as ⟨e_v67, he_v67⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s29 e_v67 (by rw [he_v67]; rfl) h_v60 h_v66 hinv29 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v67, s30, hinv30, h_v67⟩ growing hG carrying h_v58 h_v59 dropping h_v60 h_v66 he_v67 hinv29 e_v67 s29 v60 v66
  store_step with Store.apply_mk_rep s30 v59 v67 _ _ hinv30 h64 h_v59 h_v67 as ⟨v68, s31, hinv31, h_v68⟩ growing hG carrying h_v58 dropping h_v59 h_v67 hinv30 s30 v59 v67
  store_step with Store.apply_mk_rep s31 v58 v68 _ _ hinv31 h64 h_v58 h_v68 as ⟨v69, s32, hinv32, h_v69⟩ growing hG carrying dropping h_v58 h_v68 hinv31 s31 v58 v68
  case_done hinv32 hG with h_v69 in EoCases.__eo_prog_bv_extract_concat_4.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v38 hn_v39 hn_v42 hn_v43

/-- logos's `__eo_prog_bv_extract_concat_4` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_extract_concat_4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_concat_4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_concat_4
  unfold EoCases.__eo_prog_bv_extract_concat_4.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_concat_4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_extract_concat_4.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_concat_4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dextract_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dextract s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_extract.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_extract.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dextract
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_same v7 a5 with h_v7 h_a5 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_same v21 a4 with h_v21 h_a4 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by scalar_tac) hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_v18 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v18 v23 with h_v18 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v25, x_v25, h_v25⟩ else hinv4 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v25 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v28 h_v30 h_v31 dropping h_a8 h_v18 h_v23 h_v25 h_v27 hinv4 s4 v18 v23 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_same v31 a6 with h_v31 h_a6 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v28 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v34 as ⟨v37, v38, x_v37, x_v38, h_v37, h_v38, hn_v37, hn_v38⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__2b.constant s5 hinv5 h64 as ⟨v39, s6, hinv6, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v35 h_v37 h_v38 dropping h_v28 h_v30 h_v31 h_v32 h_v34 hinv5 s5 v28 v30 v31 v32 v34
  pat_same v37 v39 with h_v37 h_v39 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_same v38 a1 with h_v38 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v35 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__2b.constant s6 hinv6 h64 as ⟨v46, s7, hinv7, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v42 h_v44 h_v45 dropping h_v35 h_v37 h_v38 h_v39 h_v41 hinv6 s6 v35 v37 v38 v39 v41
  pat_same v44 v46 with h_v44 h_v46 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  pat_same v45 a3 with h_v45 h_a3 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v47, s8, hinv8, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v42 dropping h_v44 h_v45 h_v46 hinv7 s7 v44 v45 v46
  pat_same v42 v47 with h_v42 h_v47 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_extract.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v48, s9, hinv9, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v42 h_v47 hinv8 s8 v42 v47
  step as ⟨e_v49, he_v49⟩
  store_step with CtorSpec.eo_extract.construct s9 e_v49 (by rw [he_v49]; rfl) h_a4 h_a3 hinv9 h64 as ⟨v49, s10, hinv10, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v48 dropping h_a3 h_a4 he_v49 hinv9 e_v49 s9
  step as ⟨e_v50, he_v50⟩
  store_step with CtorSpec.eo_extract.construct s10 e_v50 (by rw [he_v50]; rfl) h_a2 h_a1 hinv10 h64 as ⟨v50, s11, hinv11, h_v50⟩ growing hG carrying h_a0 h_a5 h_a6 h_v48 h_v49 dropping h_a1 h_a2 he_v50 hinv10 e_v50 s10
  store_step with Store.apply_rep s11 v50 a0 _ _ hinv11 h64 h_v50 h_a0 (by ns_tac) (by ns_tac) as ⟨v51, s12, hinv12, h_v51⟩ growing hG carrying h_a0 h_a5 h_a6 h_v48 h_v49 dropping h_v50 hinv11 s11 v50
  store_step with Store.apply_rep s12 v49 v51 _ _ hinv12 h64 h_v49 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s13, hinv13, h_v52⟩ growing hG carrying h_a0 h_a5 h_a6 h_v48 dropping h_v49 h_v51 hinv12 s12 v49 v51
  store_step with Store.apply_rep s13 v48 v52 _ _ hinv13 h64 h_v48 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s14, hinv14, h_v53⟩ growing hG carrying h_a0 h_a5 h_a6 dropping h_v48 h_v52 hinv13 s13 v48 v52
  step as ⟨e_v54, he_v54⟩
  store_step with CtorSpec.eo_extract.construct s14 e_v54 (by rw [he_v54]; rfl) h_a5 h_a6 hinv14 h64 as ⟨v54, s15, hinv15, h_v54⟩ growing hG carrying h_a0 h_v53 dropping h_a5 h_a6 he_v54 hinv14 e_v54 s14
  store_step with Store.apply_rep s15 v54 a0 _ _ hinv15 h64 h_v54 h_a0 (by ns_tac) (by ns_tac) as ⟨v55, s16, hinv16, h_v55⟩ growing hG carrying h_v53 dropping h_a0 h_v54 hinv15 s15 v54
  store_step with Store.apply_rep s16 v53 v55 _ _ hinv16 h64 h_v53 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s17, hinv17, h_v56⟩ growing hG carrying dropping h_v53 h_v55 hinv16 s16 v53 v55
  case_done hinv17 hG with h_v56 in EoCases.__eo_prog_bv_extract_extract.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v27 hn_v28 hn_v30 hn_v31 hn_v34 hn_v35 hn_v37 hn_v38 hn_v41 hn_v42 hn_v44 hn_v45

/-- logos's `__eo_prog_bv_extract_extract` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dextract.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) :
    __eo_prog_bv_extract_extract x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_extract.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_extract
  unfold EoCases.__eo_prog_bv_extract_extract.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dextract_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dextract s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_extract x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dextract.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dextract
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dextract_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_bv_extract_extract.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dextract_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dextract.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8
  unfold eo__24eo_5fprog_5fbv_2dextract_2dextract
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dextract s1 a0 a1 a2 a3 a4 a5 a6 a7 a8) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_extract x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dextract_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dnot_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dnot s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_not.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_not.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dnot
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  step as ⟨e_v1, he_v1⟩
  store_step with CtorSpec.eo_extract.construct s1 e_v1 (by rw [he_v1]; rfl) h_a2 h_a1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping he_v1 hinv1 e_v1 s1
  store_step with CtorSpec.eo_bvnot.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_bvnot.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v5 dropping hinv6 s6
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_extract.construct s7 e_v7 (by rw [he_v7]; rfl) h_a2 h_a1 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v5 h_v6 dropping h_a1 h_a2 he_v7 hinv7 e_v7 s7
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v5 h_v6 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v6 v8 _ _ hinv9 h64 h_v6 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v5 dropping h_v6 h_v8 hinv9 s9 v6 v8
  store_step with Store.apply_rep s10 v5 v9 _ _ hinv10 h64 h_v5 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v5 h_v9 hinv10 s10 v5 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_bv_extract_not.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_extract_not` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dnot.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bv_extract_not x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_not.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_not
  unfold EoCases.__eo_prog_bv_extract_not.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dnot_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dnot s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_not x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dnot.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dnot
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dnot_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_extract_not.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dnot_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dnot.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbv_2dextract_2dnot
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dnot s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_not x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dnot_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_sign_extend_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_sign_extend_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v20 h_v4 hinv4 s4 v20 v4
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo_extract.construct s5 e_v22 (by rw [he_v22]; rfl) h_a2 h_a1 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping he_v22 hinv5 e_v22 s5
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo_sign_5fextend.construct s6 e_v23 (by rw [he_v23]; rfl) h_a3 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v22 dropping h_a3 he_v23 hinv6 e_v23 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v22 dropping h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v22 v24 _ _ hinv8 h64 h_v22 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v22 h_v24 hinv8 s8 v22 v24
  store_step with Store.apply_rep s9 v21 v25 _ _ hinv9 h64 h_v21 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v21 h_v25 hinv9 s9 v21 v25
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo_extract.construct s10 e_v27 (by rw [he_v27]; rfl) h_a2 h_a1 hinv10 h64 as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_v26 dropping h_a1 h_a2 he_v27 hinv10 e_v27 s10
  store_step with Store.apply_rep s11 v27 a0 _ _ hinv11 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_v26 dropping h_a0 h_v27 hinv11 s11 v27
  store_step with Store.apply_rep s12 v26 v28 _ _ hinv12 h64 h_v26 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying dropping h_v26 h_v28 hinv12 s12 v26 v28
  case_done hinv13 hG with h_v29 in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_bv_extract_sign_extend_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bv_extract_sign_extend_1 x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_sign_extend_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_sign_extend_1
  unfold EoCases.__eo_prog_bv_extract_sign_extend_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_sign_extend_1 x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_extract_sign_extend_1.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1 s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_sign_extend_1 x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3 s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_sign_extend_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_sign_extend_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a7 h_a8 h_v4 h_v6 h_v7 dropping h_a6 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a7 h_a8 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a7 h_a8 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a7 h_a8 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a8 h_v25 h_v27 h_v28 dropping h_a7 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v28 a4 with h_v28 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__2b.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a8 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by scalar_tac) hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a8 h_v32 h_v35 dropping h_v34 h_v36 hinv6 s6 v34 v36
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v32 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__2b.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a8 h_v40 h_v42 h_v43 dropping h_v32 h_v35 h_v37 h_v39 hinv7 s7 v32 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__2d.constant s8 hinv8 h64 as ⟨v51, s9, hinv9, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a8 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv8 s8 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v50 a2 with h_v50 h_a2 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v47 a1 with h_v47 h_a1 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by scalar_tac) hinv9 h64 as ⟨v52, s10, hinv10, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a8 h_v40 dropping h_v47 h_v49 h_v50 h_v51 hinv9 s9 v47 v49 v50 v51
  pat_same v40 v52 with h_v40 h_v52 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v54, x_v54, h_v54⟩ else hinv10 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v54 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v56 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v61, s11, hinv11, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_v57 h_v59 h_v60 dropping h_a8 h_v40 h_v52 h_v54 h_v56 hinv10 s10 v40 v52 v54 v56
  pat_same v59 v61 with h_v59 h_v61 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v60 a5 with h_v60 h_a5 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v57 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v63 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v68, s12, hinv12, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_v64 h_v66 h_v67 dropping h_v57 h_v59 h_v60 h_v61 h_v63 hinv11 s11 v57 v59 v60 v61 v63
  pat_same v66 v68 with h_v66 h_v68 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_unapply h_v67 as ⟨v70, v71, x_v70, x_v71, h_v70, h_v71, hn_v70, hn_v71⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__40bvsize.constant s12 hinv12 h64 as ⟨v72, s13, hinv13, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_v64 h_v70 h_v71 dropping h_v66 h_v67 h_v68 hinv12 s12 v66 v67 v68
  pat_same v70 v72 with h_v70 h_v72 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  pat_same v71 a0 with h_v71 h_a0 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 1#u32 (1) (by scalar_tac) hinv13 h64 as ⟨v73, s14, hinv14, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_v64 dropping h_v70 h_v71 h_v72 hinv13 s13 v70 v71 v72
  pat_same v64 v73 with h_v64 h_v73 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v74, s15, hinv15, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 dropping h_v64 h_v73 hinv14 s14 v64 v73
  step as ⟨e_v75, he_v75⟩
  store_step with CtorSpec.eo_extract.construct s15 e_v75 (by rw [he_v75]; rfl) h_a2 h_a1 hinv15 h64 as ⟨v75, s16, hinv16, h_v75⟩ growing hG carrying h_a0 h_a3 h_a4 h_a5 h_v74 dropping h_a1 h_a2 he_v75 hinv15 e_v75 s15
  step as ⟨e_v76, he_v76⟩
  store_step with CtorSpec.eo_sign_5fextend.construct s16 e_v76 (by rw [he_v76]; rfl) h_a3 hinv16 h64 as ⟨v76, s17, hinv17, h_v76⟩ growing hG carrying h_a0 h_a4 h_a5 h_v74 h_v75 dropping h_a3 he_v76 hinv16 e_v76 s16
  store_step with Store.apply_rep s17 v76 a0 _ _ hinv17 h64 h_v76 h_a0 (by ns_tac) (by ns_tac) as ⟨v77, s18, hinv18, h_v77⟩ growing hG carrying h_a0 h_a4 h_a5 h_v74 h_v75 dropping h_v76 hinv17 s17 v76
  store_step with Store.apply_rep s18 v75 v77 _ _ hinv18 h64 h_v75 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s19, hinv19, h_v78⟩ growing hG carrying h_a0 h_a4 h_a5 h_v74 dropping h_v75 h_v77 hinv18 s18 v75 v77
  store_step with Store.apply_rep s19 v74 v78 _ _ hinv19 h64 h_v74 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s20, hinv20, h_v79⟩ growing hG carrying h_a0 h_a4 h_a5 dropping h_v74 h_v78 hinv19 s19 v74 v78
  step as ⟨e_v80, he_v80⟩
  store_step with CtorSpec.eo_repeat.construct s20 e_v80 (by rw [he_v80]; rfl) h_a4 hinv20 h64 as ⟨v80, s21, hinv21, h_v80⟩ growing hG carrying h_a0 h_a5 h_v79 dropping h_a4 he_v80 hinv20 e_v80 s20
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo_extract.construct s21 e_v81 (by rw [he_v81]; rfl) h_a5 h_a5 hinv21 h64 as ⟨v81, s22, hinv22, h_v81⟩ growing hG carrying h_a0 h_v79 h_v80 dropping h_a5 he_v81 hinv21 e_v81 s21
  store_step with Store.apply_rep s22 v81 a0 _ _ hinv22 h64 h_v81 h_a0 (by ns_tac) (by ns_tac) as ⟨v82, s23, hinv23, h_v82⟩ growing hG carrying h_v79 h_v80 dropping h_a0 h_v81 hinv22 s22 v81
  store_step with Store.apply_rep s23 v80 v82 _ _ hinv23 h64 h_v80 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s24, hinv24, h_v83⟩ growing hG carrying h_v79 dropping h_v80 h_v82 hinv23 s23 v80 v82
  store_step with Store.apply_rep s24 v79 v83 _ _ hinv24 h64 h_v79 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s25, hinv25, h_v84⟩ growing hG carrying dropping h_v79 h_v83 hinv24 s24 v79 v83
  case_done hinv25 hG with h_v84 in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v56 hn_v57 hn_v59 hn_v60 hn_v63 hn_v64 hn_v66 hn_v67 hn_v70 hn_v71

/-- logos's `__eo_prog_bv_extract_sign_extend_3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) :
    __eo_prog_bv_extract_sign_extend_3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_sign_extend_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_sign_extend_3
  unfold EoCases.__eo_prog_bv_extract_sign_extend_3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3 s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_sign_extend_3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hc0 in EoCases.__eo_prog_bv_extract_sign_extend_3.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8
  unfold eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_sign_extend_3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dwhole_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dwhole s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_whole.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_whole.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dwhole
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_whole.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  store_step with CtorSpec.eo__2d.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_v4 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  store_step with CtorSpec.eo__40bvsize.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_v4 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  pat_same v25 a0 with h_v25 h_a0 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v27, s5, hinv5, h_v27⟩ growing hG carrying h_a0 h_a1 h_v4 h_v18 dropping h_v24 h_v25 h_v26 hinv4 s4 v24 v25 v26
  pat_same v18 v27 with h_v18 h_v27 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v28, s6, hinv6, h_v28⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v18 h_v27 hinv5 s5 v18 v27
  pat_same v4 v28 with h_v4 h_v28 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_whole.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v29, s7, hinv7, h_v29⟩ growing hG carrying h_a0 h_a1 dropping h_v28 h_v4 hinv6 s6 v28 v4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v30, s8, hinv8, h_v30⟩ growing hG carrying h_a0 h_a1 h_v29 dropping hinv7 s7
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo_extract.construct s8 e_v31 (by rw [he_v31]; rfl) h_a1 h_v30 hinv8 h64 as ⟨v31, s9, hinv9, h_v31⟩ growing hG carrying h_a0 h_v29 dropping h_a1 h_v30 he_v31 hinv8 e_v31 s8 v30
  store_step with Store.apply_rep s9 v31 a0 _ _ hinv9 h64 h_v31 h_a0 (by ns_tac) (by ns_tac) as ⟨v32, s10, hinv10, h_v32⟩ growing hG carrying h_a0 h_v29 dropping h_v31 hinv9 s9 v31
  store_step with Store.apply_rep s10 v29 v32 _ _ hinv10 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s11, hinv11, h_v33⟩ growing hG carrying h_a0 dropping h_v29 h_v32 hinv10 s10 v29 v32
  store_step with Store.apply_rep s11 v33 a0 _ _ hinv11 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s12, hinv12, h_v34⟩ growing hG carrying dropping h_a0 h_v33 hinv11 s11 v33
  case_done hinv12 hG with h_v34 in EoCases.__eo_prog_bv_extract_whole.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25

/-- logos's `__eo_prog_bv_extract_whole` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dwhole.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bv_extract_whole x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_whole.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_whole
  unfold EoCases.__eo_prog_bv_extract_whole.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dextract_2dwhole_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dwhole s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_whole x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dwhole.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dwhole
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dwhole_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_extract_whole.case_0

theorem eo__24eo_5fprog_5fbv_2dextract_2dwhole_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dwhole.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbv_2dextract_2dwhole
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dwhole s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_whole x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dwhole_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_const_children_1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_const_children_1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by scalar_tac) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s4 e_v4 (by rw [he_v4]; rfl) h_v3 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v3 he_v4 hinv4 e_v4 s4 v3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by scalar_tac) hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v2 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v4 h_v5 hinv6 s6 v4 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 1#u32 (1) (by scalar_tac) hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v0 h_v7 dropping hinv8 s8
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s9 e_v9 (by rw [he_v9]; rfl) h_v8 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v0 h_v7 dropping h_v8 he_v9 hinv9 e_v9 s9 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by scalar_tac) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v0 h_v7 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v0 h_v7 dropping h_v10 h_v9 hinv11 s11 v10 v9
  store_step with Store.apply_rep s12 v7 v11 _ _ hinv12 h64 h_v7 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_v0 dropping h_v11 h_v7 hinv12 s12 v11 v7
  store_step with Store.apply_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with CtorSpec.eo_bvnot.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v14 a0 _ _ hinv15 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v13 dropping h_a0 h_v14 hinv15 s15 v14
  store_step with Store.apply_rep s16 v13 v15 _ _ hinv16 h64 h_v13 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v13 h_v15 hinv16 s16 v13 v15
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bv_ite_const_children_1.case_0 using hn_a0

/-- logos's `__eo_prog_bv_ite_const_children_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_ite_const_children_1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_const_children_1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_const_children_1
  unfold EoCases.__eo_prog_bv_ite_const_children_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_const_children_1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_ite_const_children_1.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_const_children_1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_const_children_2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_const_children_2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by scalar_tac) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s4 e_v4 (by rw [he_v4]; rfl) h_v3 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v3 he_v4 hinv4 e_v4 s4 v3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by scalar_tac) hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v2 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v4 h_v5 hinv6 s6 v4 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 1#u32 (1) (by scalar_tac) hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v0 h_v7 dropping hinv8 s8
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s9 e_v9 (by rw [he_v9]; rfl) h_v8 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v0 h_v7 dropping h_v8 he_v9 hinv9 e_v9 s9 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v0 h_v7 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v0 h_v7 dropping h_v10 h_v9 hinv11 s11 v10 v9
  store_step with Store.apply_rep s12 v7 v11 _ _ hinv12 h64 h_v7 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_v0 dropping h_v11 h_v7 hinv12 s12 v11 v7
  store_step with Store.apply_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with Store.apply_rep s14 v13 a0 _ _ hinv14 h64 h_v13 h_a0 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_a0 h_v13 hinv14 s14 v13
  case_done hinv15 hG with h_v14 in EoCases.__eo_prog_bv_ite_const_children_2.case_0 using hn_a0

/-- logos's `__eo_prog_bv_ite_const_children_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_ite_const_children_2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_const_children_2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_const_children_2
  unfold EoCases.__eo_prog_bv_ite_const_children_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_const_children_2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_ite_const_children_2.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_const_children_2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dchildren_2d2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_const_cond_1.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_const_cond_1.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by scalar_tac) hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_v2 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 he_v3 hinv3 e_v3 s3 v2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v1 v5 _ _ hinv6 h64 h_v1 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v5 hinv6 s6 v1 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v0 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_a0 h_v9 hinv10 s10 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_bv_ite_const_cond_1.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ite_const_cond_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ite_const_cond_1 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_const_cond_1.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_const_cond_1
  unfold EoCases.__eo_prog_bv_ite_const_cond_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_const_cond_1 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ite_const_cond_1.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_const_cond_1 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d1_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_const_cond_2.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_const_cond_2.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by scalar_tac) hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_v2 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 he_v3 hinv3 e_v3 s3 v2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v1 v5 _ _ hinv6 h64 h_v1 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v5 hinv6 s6 v1 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v0 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_a1 h_v9 hinv10 s10 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_bv_ite_const_cond_2.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ite_const_cond_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ite_const_cond_2 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_const_cond_2.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_const_cond_2
  unfold EoCases.__eo_prog_bv_ite_const_cond_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_const_cond_2 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ite_const_cond_2.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_const_cond_2 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dconst_2dcond_2d2_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_equal_children.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_equal_children.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_v0 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a1 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bv_ite_equal_children.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ite_equal_children` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ite_equal_children x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_equal_children.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_equal_children
  unfold EoCases.__eo_prog_bv_ite_equal_children.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_equal_children x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ite_equal_children.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_equal_children x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dchildren_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_equal_cond_1.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_equal_cond_1.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_bvite.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a3 h_v0 h_v2 dropping h_a2 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a3 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.apply_rep s8 v7 a3 _ _ hinv8 h64 h_v7 h_a3 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a3 h_v0 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a3 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_bvite.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a3 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a0 _ _ hinv11 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a1 h_a3 h_v9 dropping h_a0 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v11 a1 _ _ hinv12 h64 h_v11 h_a1 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a3 h_v9 dropping h_a1 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v12 a3 _ _ hinv13 h64 h_v12 h_a3 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v9 dropping h_a3 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v9 v13 _ _ hinv14 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv14 s14 v13 v9
  case_done hinv15 hG with h_v14 in EoCases.__eo_prog_bv_ite_equal_cond_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_ite_equal_cond_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ite_equal_cond_1 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_equal_cond_1.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_equal_cond_1
  unfold EoCases.__eo_prog_bv_ite_equal_cond_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_equal_cond_1 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ite_equal_cond_1.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_equal_cond_1 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_equal_cond_2.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_equal_cond_2.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_bvite.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a0 _ _ hinv5 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a3 h_v0 h_v3 dropping h_a2 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a3 h_v0 h_v3 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v3 v7 _ _ hinv8 h64 h_v3 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a3 h_v0 dropping h_v3 h_v7 hinv8 s8 v3 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a3 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_bvite.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a3 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a0 _ _ hinv11 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a1 h_a3 h_v9 dropping h_a0 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v11 a1 _ _ hinv12 h64 h_v11 h_a1 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a3 h_v9 dropping h_a1 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v12 a3 _ _ hinv13 h64 h_v12 h_a3 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v9 dropping h_a3 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v9 v13 _ _ hinv14 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv14 s14 v13 v9
  case_done hinv15 hG with h_v14 in EoCases.__eo_prog_bv_ite_equal_cond_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_ite_equal_cond_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ite_equal_cond_2 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_equal_cond_2.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_equal_cond_2
  unfold EoCases.__eo_prog_bv_ite_equal_cond_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_equal_cond_2 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ite_equal_cond_2.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_equal_cond_2 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_equal_cond_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_equal_cond_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_bvite.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v0 h_v2 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v0 h_v2 dropping h_a2 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with CtorSpec.eo_bvite.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v0 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v0 h_v7 dropping h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v9 a3 _ _ hinv10 h64 h_v9 h_a3 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a4 h_v0 h_v7 dropping h_a3 h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v10 a4 _ _ hinv11 h64 h_v10 h_a4 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a4 h_v0 h_v7 dropping h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v7 v11 _ _ hinv12 h64 h_v7 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a4 h_v0 dropping h_v11 h_v7 hinv12 s12 v11 v7
  store_step with Store.apply_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a4 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with CtorSpec.eo_bvite.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a4 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v14 a0 _ _ hinv15 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a4 h_v13 dropping h_a0 h_v14 hinv15 s15 v14
  store_step with Store.apply_rep s16 v15 a1 _ _ hinv16 h64 h_v15 h_a1 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a4 h_v13 dropping h_a1 h_v15 hinv16 s16 v15
  store_step with Store.apply_rep s17 v16 a4 _ _ hinv17 h64 h_v16 h_a4 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v13 dropping h_a4 h_v16 hinv17 s17 v16
  store_step with Store.apply_rep s18 v13 v17 _ _ hinv18 h64 h_v13 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying dropping h_v13 h_v17 hinv18 s18 v13 v17
  case_done hinv19 hG with h_v18 in EoCases.__eo_prog_bv_ite_equal_cond_3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bv_ite_equal_cond_3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bv_ite_equal_cond_3 x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_equal_cond_3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_equal_cond_3
  unfold EoCases.__eo_prog_bv_ite_equal_cond_3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_equal_cond_3 x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_ite_equal_cond_3.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3 s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_equal_cond_3 x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dequal_2dcond_2d3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_merge_else_else.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_merge_else_else.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a3 _ _ hinv3 h64 h_v2 h_a3 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_bvite.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v3 v7 _ _ hinv8 h64 h_v3 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v3 h_v7 hinv8 s8 v3 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_bvite.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_bvand.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_bvnot.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v12 a0 _ _ hinv13 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v11 dropping h_a0 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v11 v13 _ _ hinv14 h64 h_v11 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 dropping h_v11 h_v13 hinv14 s14 v11 v13
  store_step with CtorSpec.eo_bvand.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v15 a1 _ _ hinv16 h64 h_v15 h_a1 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 dropping h_a1 h_v15 hinv16 s16 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s17 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v14 v18 _ _ hinv19 h64 h_v14 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 dropping h_v14 h_v18 hinv19 s19 v14 v18
  store_step with Store.apply_rep s20 v10 v19 _ _ hinv20 h64 h_v10 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_a3 h_v9 dropping h_v10 h_v19 hinv20 s20 v10 v19
  store_step with Store.apply_rep s21 v20 a2 _ _ hinv21 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a3 h_v9 dropping h_a2 h_v20 hinv21 s21 v20
  store_step with Store.apply_rep s22 v21 a3 _ _ hinv22 h64 h_v21 h_a3 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v9 dropping h_a3 h_v21 hinv22 s22 v21
  store_step with Store.apply_rep s23 v9 v22 _ _ hinv23 h64 h_v9 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying dropping h_v22 h_v9 hinv23 s23 v22 v9
  case_done hinv24 hG with h_v23 in EoCases.__eo_prog_bv_ite_merge_else_else.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_ite_merge_else_else` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ite_merge_else_else x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_merge_else_else.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_merge_else_else
  unfold EoCases.__eo_prog_bv_ite_merge_else_else.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_merge_else_else x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ite_merge_else_else.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_merge_else_else x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2delse_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_merge_else_if.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_merge_else_if.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_bvite.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a2 _ _ hinv5 h64 h_v4 h_a2 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a3 _ _ hinv6 h64 h_v5 h_a3 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.apply_rep s8 v7 a3 _ _ hinv8 h64 h_v7 h_a3 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_bvite.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_bvand.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with CtorSpec.eo_bvand.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v13 a1 _ _ hinv14 h64 h_v13 h_a1 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 dropping h_a1 h_v13 hinv14 s14 v13
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s15 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v14 v15 _ _ hinv16 h64 h_v14 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 dropping h_v14 h_v15 hinv16 s16 v14 v15
  store_step with Store.apply_rep s17 v12 v16 _ _ hinv17 h64 h_v12 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 dropping h_v12 h_v16 hinv17 s17 v12 v16
  store_step with Store.apply_rep s18 v10 v17 _ _ hinv18 h64 h_v10 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_a3 h_v9 dropping h_v10 h_v17 hinv18 s18 v10 v17
  store_step with Store.apply_rep s19 v18 a2 _ _ hinv19 h64 h_v18 h_a2 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a3 h_v9 dropping h_a2 h_v18 hinv19 s19 v18
  store_step with Store.apply_rep s20 v19 a3 _ _ hinv20 h64 h_v19 h_a3 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v9 dropping h_a3 h_v19 hinv20 s20 v19
  store_step with Store.apply_rep s21 v9 v20 _ _ hinv21 h64 h_v9 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying dropping h_v20 h_v9 hinv21 s21 v20 v9
  case_done hinv22 hG with h_v21 in EoCases.__eo_prog_bv_ite_merge_else_if.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_ite_merge_else_if` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ite_merge_else_if x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_merge_else_if.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_merge_else_if
  unfold EoCases.__eo_prog_bv_ite_merge_else_if.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_merge_else_if x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ite_merge_else_if.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_merge_else_if x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2delse_2dif_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_merge_then_else.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_merge_then_else.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a2 _ _ hinv3 h64 h_v2 h_a2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_bvite.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v3 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v3 v7 _ _ hinv8 h64 h_v3 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v3 h_v7 hinv8 s8 v3 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_bvite.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_bvand.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_bvnot.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v12 a0 _ _ hinv13 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v11 dropping h_a0 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v11 v13 _ _ hinv14 h64 h_v11 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 dropping h_v11 h_v13 hinv14 s14 v11 v13
  store_step with CtorSpec.eo_bvand.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_bvnot.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v14 h_v15 dropping hinv16 s16
  store_step with Store.apply_rep s17 v16 a1 _ _ hinv17 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 h_v15 dropping h_a1 h_v16 hinv17 s17 v16
  store_step with Store.apply_rep s18 v15 v17 _ _ hinv18 h64 h_v15 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 dropping h_v15 h_v17 hinv18 s18 v15 v17
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s19 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 h_v18 dropping hinv19 s19
  store_step with Store.apply_rep s20 v18 v19 _ _ hinv20 h64 h_v18 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v14 dropping h_v18 h_v19 hinv20 s20 v18 v19
  store_step with Store.apply_rep s21 v14 v20 _ _ hinv21 h64 h_v14 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 dropping h_v14 h_v20 hinv21 s21 v14 v20
  store_step with Store.apply_rep s22 v10 v21 _ _ hinv22 h64 h_v10 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a2 h_a3 h_v9 dropping h_v10 h_v21 hinv22 s22 v10 v21
  store_step with Store.apply_rep s23 v22 a3 _ _ hinv23 h64 h_v22 h_a3 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a2 h_v9 dropping h_a3 h_v22 hinv23 s23 v22
  store_step with Store.apply_rep s24 v23 a2 _ _ hinv24 h64 h_v23 h_a2 (by ns_tac) (by ns_tac) as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v9 dropping h_a2 h_v23 hinv24 s24 v23
  store_step with Store.apply_rep s25 v9 v24 _ _ hinv25 h64 h_v9 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying dropping h_v24 h_v9 hinv25 s25 v24 v9
  case_done hinv26 hG with h_v25 in EoCases.__eo_prog_bv_ite_merge_then_else.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_ite_merge_then_else` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ite_merge_then_else x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_merge_then_else.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_merge_then_else
  unfold EoCases.__eo_prog_bv_ite_merge_then_else.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_merge_then_else x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ite_merge_then_else.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_merge_then_else x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2delse_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_merge_then_if.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_merge_then_if.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_bvite.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a2 _ _ hinv5 h64 h_v4 h_a2 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a3 _ _ hinv6 h64 h_v5 h_a3 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.apply_rep s8 v7 a2 _ _ hinv8 h64 h_v7 h_a2 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_bvite.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_bvand.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with CtorSpec.eo_bvand.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v12 dropping hinv13 s13
  store_step with CtorSpec.eo_bvnot.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v9 h_v10 h_v12 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v14 a1 _ _ hinv15 h64 h_v14 h_a1 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 h_v13 dropping h_a1 h_v14 hinv15 s15 v14
  store_step with Store.apply_rep s16 v13 v15 _ _ hinv16 h64 h_v13 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 dropping h_v13 h_v15 hinv16 s16 v13 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s17 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 h_v12 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v12 v18 _ _ hinv19 h64 h_v12 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a2 h_a3 h_v9 h_v10 dropping h_v12 h_v18 hinv19 s19 v12 v18
  store_step with Store.apply_rep s20 v10 v19 _ _ hinv20 h64 h_v10 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_a3 h_v9 dropping h_v10 h_v19 hinv20 s20 v10 v19
  store_step with Store.apply_rep s21 v20 a3 _ _ hinv21 h64 h_v20 h_a3 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a2 h_v9 dropping h_a3 h_v20 hinv21 s21 v20
  store_step with Store.apply_rep s22 v21 a2 _ _ hinv22 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v9 dropping h_a2 h_v21 hinv22 s22 v21
  store_step with Store.apply_rep s23 v9 v22 _ _ hinv23 h64 h_v9 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying dropping h_v22 h_v9 hinv23 s23 v22 v9
  case_done hinv24 hG with h_v23 in EoCases.__eo_prog_bv_ite_merge_then_if.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_ite_merge_then_if` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ite_merge_then_if x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_merge_then_if.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_merge_then_if
  unfold EoCases.__eo_prog_bv_ite_merge_then_if.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_merge_then_if x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_ite_merge_then_if.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_merge_then_if x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dmerge_2dthen_2dif_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_width_one.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_width_one.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_ite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s5 e_v5 (by rw [he_v5]; rfl) h_v4 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping h_v4 he_v5 hinv5 e_v5 s5 v4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by scalar_tac) hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_rep s8 v3 v7 _ _ hinv8 h64 h_v3 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v3 h_v7 hinv8 s8 v3 v7
  store_step with Store.apply_rep s9 v1 v8 _ _ hinv9 h64 h_v1 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v8 hinv9 s9 v1 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by scalar_tac) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v0 h_v9 dropping hinv10 s10
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v11 (by rw [he_v11]; rfl) h_v10 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v0 h_v9 dropping h_v10 he_v11 hinv11 e_v11 s11 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 1#u32 (1) (by scalar_tac) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_v0 h_v9 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_v0 h_v9 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v9 v13 _ _ hinv14 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_v0 dropping h_v13 h_v9 hinv14 s14 v13 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 1#u32 (1) (by scalar_tac) hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_v0 h_v14 dropping hinv15 s15
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v16 (by rw [he_v16]; rfl) h_v15 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_v0 h_v14 dropping h_v15 he_v16 hinv16 e_v16 s16 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_v0 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_v0 h_v14 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v14 v18 _ _ hinv19 h64 h_v14 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_v0 dropping h_v14 h_v18 hinv19 s19 v14 v18
  store_step with Store.apply_rep s20 v0 v19 _ _ hinv20 h64 h_v0 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 dropping h_v0 h_v19 hinv20 s20 v0 v19
  store_step with Store.apply_rep s21 v20 a0 _ _ hinv21 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying dropping h_a0 h_v20 hinv21 s21 v20
  case_done hinv22 hG with h_v21 in EoCases.__eo_prog_bv_ite_width_one.case_0 using hn_a0

/-- logos's `__eo_prog_bv_ite_width_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dwidth_2done.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_ite_width_one x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_width_one.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_width_one
  unfold EoCases.__eo_prog_bv_ite_width_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_width_one x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dwidth_2done.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_ite_width_one.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dwidth_2done.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dite_2dwidth_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_width_one x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ite_width_one_not.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ite_width_one_not.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_ite.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s5 e_v5 (by rw [he_v5]; rfl) h_v4 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping h_v4 he_v5 hinv5 e_v5 s5 v4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by scalar_tac) hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v0 h_v1 h_v3 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_rep s8 v3 v7 _ _ hinv8 h64 h_v3 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v3 h_v7 hinv8 s8 v3 v7
  store_step with Store.apply_rep s9 v1 v8 _ _ hinv9 h64 h_v1 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v8 hinv9 s9 v1 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by scalar_tac) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v0 h_v9 dropping hinv10 s10
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v11 (by rw [he_v11]; rfl) h_v10 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v0 h_v9 dropping h_v10 he_v11 hinv11 e_v11 s11 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 1#u32 (1) (by scalar_tac) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_v0 h_v9 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_v0 h_v9 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v9 v13 _ _ hinv14 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_v0 dropping h_v13 h_v9 hinv14 s14 v13 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 1#u32 (1) (by scalar_tac) hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_v0 h_v14 dropping hinv15 s15
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v16 (by rw [he_v16]; rfl) h_v15 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_v0 h_v14 dropping h_v15 he_v16 hinv16 e_v16 s16 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_v0 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_v0 h_v14 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v14 v18 _ _ hinv19 h64 h_v14 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_v0 dropping h_v14 h_v18 hinv19 s19 v14 v18
  store_step with Store.apply_rep s20 v0 v19 _ _ hinv20 h64 h_v0 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 dropping h_v0 h_v19 hinv20 s20 v0 v19
  store_step with CtorSpec.eo_bvnot.constant s21 hinv21 h64 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_v20 dropping hinv21 s21
  store_step with Store.apply_rep s22 v21 a0 _ _ hinv22 h64 h_v21 h_a0 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v20 dropping h_a0 h_v21 hinv22 s22 v21
  store_step with Store.apply_rep s23 v20 v22 _ _ hinv23 h64 h_v20 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying dropping h_v20 h_v22 hinv23 s23 v20 v22
  case_done hinv24 hG with h_v23 in EoCases.__eo_prog_bv_ite_width_one_not.case_0 using hn_a0

/-- logos's `__eo_prog_bv_ite_width_one_not` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_ite_width_one_not x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ite_width_one_not.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ite_width_one_not
  unfold EoCases.__eo_prog_bv_ite_width_one_not.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ite_width_one_not x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_ite_width_one_not.case_0

theorem eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_ite_width_one_not x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dite_2dwidth_2done_2dnot_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_lshr_by_const_0.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_lshr_by_const_0.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvlshr.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_a1 he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_a0 h_v7 hinv8 s8 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bv_lshr_by_const_0.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_lshr_by_const_0` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_lshr_by_const_0 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_lshr_by_const_0.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_lshr_by_const_0
  unfold EoCases.__eo_prog_bv_lshr_by_const_0.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_lshr_by_const_0 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_lshr_by_const_0.case_0

theorem eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_lshr_by_const_0 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d0_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_lshr_by_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_lshr_by_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v25 h_v27 h_v28 dropping h_a5 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_same v28 a3 with h_v28 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__2d.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v32 h_v38 h_v39 dropping h_v34 h_v35 h_v36 hinv6 s6 v34 v35 v36
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  pat_same v39 a0 with h_v39 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by scalar_tac) hinv7 h64 as ⟨v41, s8, hinv8, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v32 dropping h_v38 h_v39 h_v40 hinv7 s7 v38 v39 v40
  pat_same v32 v41 with h_v32 h_v41 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v42, s9, hinv9, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v32 h_v41 hinv8 s8 v32 v41
  store_step with CtorSpec.eo_bvlshr.constant s9 hinv9 h64 as ⟨v43, s10, hinv10, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v42 dropping hinv9 s9
  store_step with Store.apply_rep s10 v43 a0 _ _ hinv10 h64 h_v43 h_a0 (by ns_tac) (by ns_tac) as ⟨v44, s11, hinv11, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v42 dropping h_v43 hinv10 s10 v43
  step as ⟨e_v45, he_v45⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v45 (by rw [he_v45]; rfl) h_a2 hinv11 h64 as ⟨v45, s12, hinv12, h_v45⟩ growing hG carrying h_a0 h_a1 h_a3 h_v42 h_v44 dropping h_a2 he_v45 hinv11 e_v45 s11
  store_step with Store.apply_rep s12 v45 a1 _ _ hinv12 h64 h_v45 h_a1 (by ns_tac) (by ns_tac) as ⟨v46, s13, hinv13, h_v46⟩ growing hG carrying h_a0 h_a1 h_a3 h_v42 h_v44 dropping h_v45 hinv12 s12 v45
  store_step with Store.apply_rep s13 v44 v46 _ _ hinv13 h64 h_v44 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s14, hinv14, h_v47⟩ growing hG carrying h_a0 h_a1 h_a3 h_v42 dropping h_v44 h_v46 hinv13 s13 v44 v46
  store_step with Store.apply_rep s14 v42 v47 _ _ hinv14 h64 h_v42 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s15, hinv15, h_v48⟩ growing hG carrying h_a0 h_a1 h_a3 dropping h_v42 h_v47 hinv14 s14 v42 v47
  store_step with CtorSpec.eo_concat.constant s15 hinv15 h64 as ⟨v49, s16, hinv16, h_v49⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 dropping hinv15 s15
  step as ⟨e_v50, he_v50⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v50 (by rw [he_v50]; rfl) h_a1 hinv16 h64 as ⟨v50, s17, hinv17, h_v50⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 dropping he_v50 hinv16 e_v50 s16
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v51, s18, hinv18, h_v51⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 h_v50 dropping hinv17 s17
  store_step with Store.apply_rep s18 v50 v51 _ _ hinv18 h64 h_v50 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s19, hinv19, h_v52⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v49 dropping h_v50 h_v51 hinv18 s18 v50 v51
  store_step with Store.apply_rep s19 v49 v52 _ _ hinv19 h64 h_v49 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s20, hinv20, h_v53⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 dropping h_v49 h_v52 hinv19 s19 v49 v52
  store_step with CtorSpec.eo_concat.constant s20 hinv20 h64 as ⟨v54, s21, hinv21, h_v54⟩ growing hG carrying h_a0 h_a1 h_a3 h_v48 h_v53 dropping hinv20 s20
  step as ⟨e_v55, he_v55⟩
  store_step with CtorSpec.eo_extract.construct s21 e_v55 (by rw [he_v55]; rfl) h_a3 h_a1 hinv21 h64 as ⟨v55, s22, hinv22, h_v55⟩ growing hG carrying h_a0 h_v48 h_v53 h_v54 dropping h_a1 h_a3 he_v55 hinv21 e_v55 s21
  store_step with Store.apply_rep s22 v55 a0 _ _ hinv22 h64 h_v55 h_a0 (by ns_tac) (by ns_tac) as ⟨v56, s23, hinv23, h_v56⟩ growing hG carrying h_v48 h_v53 h_v54 dropping h_a0 h_v55 hinv22 s22 v55
  store_step with Store.apply_rep s23 v54 v56 _ _ hinv23 h64 h_v54 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s24, hinv24, h_v57⟩ growing hG carrying h_v48 h_v53 dropping h_v54 h_v56 hinv23 s23 v54 v56
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s24 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv24 h64 as ⟨v58, s25, hinv25, h_v58⟩ growing hG carrying h_v48 h_v53 h_v57 dropping hinv24 s24
  store_step with Store.apply_rep s25 v57 v58 _ _ hinv25 h64 h_v57 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s26, hinv26, h_v59⟩ growing hG carrying h_v48 h_v53 dropping h_v57 h_v58 hinv25 s25 v57 v58
  store_step with Store.apply_rep s26 v53 v59 _ _ hinv26 h64 h_v53 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s27, hinv27, h_v60⟩ growing hG carrying h_v48 dropping h_v53 h_v59 hinv26 s26 v53 v59
  store_step with Store.apply_rep s27 v48 v60 _ _ hinv27 h64 h_v48 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s28, hinv28, h_v61⟩ growing hG carrying dropping h_v48 h_v60 hinv27 s27 v48 v60
  case_done hinv28 hG with h_v61 in EoCases.__eo_prog_bv_lshr_by_const_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39

/-- logos's `__eo_prog_bv_lshr_by_const_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_lshr_by_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_lshr_by_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_lshr_by_const_1
  unfold EoCases.__eo_prog_bv_lshr_by_const_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_lshr_by_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_lshr_by_const_1.case_0

theorem eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_lshr_by_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_lshr_by_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_lshr_by_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v27 h_v28 dropping h_a4 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__3c.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v32 h_v34 h_v35 dropping h_v27 h_v28 h_v29 h_v31 hinv5 s5 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_same v35 a1 with h_v35 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v38 h_v39 dropping h_v32 h_v34 h_v35 h_v36 hinv6 s6 v32 v34 v35 v36
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v42 h_v43 dropping h_v38 h_v39 h_v40 hinv7 s7 v38 v39 v40
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  pat_same v43 a0 with h_v43 h_a0 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v45, s9, hinv9, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping h_v42 h_v43 h_v44 hinv8 s8 v42 v43 v44
  pat_same v25 v45 with h_v25 h_v45 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v46, s10, hinv10, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v25 h_v45 hinv9 s9 v25 v45
  store_step with CtorSpec.eo_bvlshr.constant s10 hinv10 h64 as ⟨v47, s11, hinv11, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_v46 dropping hinv10 s10
  store_step with Store.apply_rep s11 v47 a0 _ _ hinv11 h64 h_v47 h_a0 (by ns_tac) (by ns_tac) as ⟨v48, s12, hinv12, h_v48⟩ growing hG carrying h_a1 h_a2 h_v46 dropping h_a0 h_v47 hinv11 s11 v47
  step as ⟨e_v49, he_v49⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s12 e_v49 (by rw [he_v49]; rfl) h_a2 hinv12 h64 as ⟨v49, s13, hinv13, h_v49⟩ growing hG carrying h_a1 h_a2 h_v46 h_v48 dropping he_v49 hinv12 e_v49 s12
  store_step with Store.apply_rep s13 v49 a1 _ _ hinv13 h64 h_v49 h_a1 (by ns_tac) (by ns_tac) as ⟨v50, s14, hinv14, h_v50⟩ growing hG carrying h_a2 h_v46 h_v48 dropping h_a1 h_v49 hinv13 s13 v49
  store_step with Store.apply_rep s14 v48 v50 _ _ hinv14 h64 h_v48 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s15, hinv15, h_v51⟩ growing hG carrying h_a2 h_v46 dropping h_v48 h_v50 hinv14 s14 v48 v50
  store_step with Store.apply_rep s15 v46 v51 _ _ hinv15 h64 h_v46 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s16, hinv16, h_v52⟩ growing hG carrying h_a2 dropping h_v46 h_v51 hinv15 s15 v46 v51
  step as ⟨e_v53, he_v53⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s16 e_v53 (by rw [he_v53]; rfl) h_a2 hinv16 h64 as ⟨v53, s17, hinv17, h_v53⟩ growing hG carrying h_v52 dropping h_a2 he_v53 hinv16 e_v53 s16
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by scalar_tac) hinv17 h64 as ⟨v54, s18, hinv18, h_v54⟩ growing hG carrying h_v52 h_v53 dropping hinv17 s17
  store_step with Store.apply_rep s18 v53 v54 _ _ hinv18 h64 h_v53 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s19, hinv19, h_v55⟩ growing hG carrying h_v52 dropping h_v53 h_v54 hinv18 s18 v53 v54
  store_step with Store.apply_rep s19 v52 v55 _ _ hinv19 h64 h_v52 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s20, hinv20, h_v56⟩ growing hG carrying dropping h_v52 h_v55 hinv19 s19 v52 v55
  case_done hinv20 hG with h_v56 in EoCases.__eo_prog_bv_lshr_by_const_2.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v42 hn_v43

/-- logos's `__eo_prog_bv_lshr_by_const_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bv_lshr_by_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_lshr_by_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_lshr_by_const_2
  unfold EoCases.__eo_prog_bv_lshr_by_const_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_lshr_by_const_2 x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_lshr_by_const_2.case_0

theorem eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2 s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bv_lshr_by_const_2 x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dlshr_2dby_2dconst_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dlshr_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dlshr_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_lshr_zero.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_lshr_zero.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dlshr_2dzero
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvlshr.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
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
  case_done hinv12 hG with h_v11 in EoCases.__eo_prog_bv_lshr_zero.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_lshr_zero` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dlshr_2dzero.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_lshr_zero x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_lshr_zero.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_lshr_zero
  unfold EoCases.__eo_prog_bv_lshr_zero.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dlshr_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dlshr_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_lshr_zero x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dlshr_2dzero.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dlshr_2dzero
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dlshr_2dzero_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_lshr_zero.case_0

theorem eo__24eo_5fprog_5fbv_2dlshr_2dzero_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dlshr_2dzero.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dlshr_2dzero
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dlshr_2dzero s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_lshr_zero x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dlshr_2dzero_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dlt_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dlt_2dself s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_lt_self.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_lt_self.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dlt_2dself
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_bvslt.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v4 h_v5 hinv6 s6 v4 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bv_lt_self.case_0 using hn_a0

/-- logos's `__eo_prog_bv_lt_self` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dlt_2dself.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_lt_self x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_lt_self.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_lt_self
  unfold EoCases.__eo_prog_bv_lt_self.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dlt_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dlt_2dself s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_lt_self x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dlt_2dself.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dlt_2dself
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dlt_2dself_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_lt_self.case_0

theorem eo__24eo_5fprog_5fbv_2dlt_2dself_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dlt_2dself.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dlt_2dself
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dlt_2dself s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_lt_self x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dlt_2dself_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_merge_sign_extend_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_merge_sign_extend_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_same v7 a3 with h_v7 h_a3 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  store_step with CtorSpec.eo__2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  pat_same v21 a2 with h_v21 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by scalar_tac) hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v18 v23 with h_v18 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v18 h_v23 hinv4 s4 v18 v23
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo_sign_5fextend.construct s5 e_v25 (by rw [he_v25]; rfl) h_a1 hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a2 h_a3 h_v24 dropping h_a1 he_v25 hinv5 e_v25 s5
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo_sign_5fextend.construct s6 e_v26 (by rw [he_v26]; rfl) h_a2 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a3 h_v24 h_v25 dropping h_a2 he_v26 hinv6 e_v26 s6
  store_step with Store.apply_rep s7 v26 a0 _ _ hinv7 h64 h_v26 h_a0 (by ns_tac) (by ns_tac) as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a0 h_a3 h_v24 h_v25 dropping h_v26 hinv7 s7 v26
  store_step with Store.apply_rep s8 v25 v27 _ _ hinv8 h64 h_v25 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a0 h_a3 h_v24 dropping h_v25 h_v27 hinv8 s8 v25 v27
  store_step with Store.apply_rep s9 v24 v28 _ _ hinv9 h64 h_v24 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_a0 h_a3 dropping h_v24 h_v28 hinv9 s9 v24 v28
  step as ⟨e_v30, he_v30⟩
  store_step with CtorSpec.eo_sign_5fextend.construct s10 e_v30 (by rw [he_v30]; rfl) h_a3 hinv10 h64 as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_a0 h_v29 dropping h_a3 he_v30 hinv10 e_v30 s10
  store_step with Store.apply_rep s11 v30 a0 _ _ hinv11 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_v29 dropping h_a0 h_v30 hinv11 s11 v30
  store_step with Store.apply_rep s12 v29 v31 _ _ hinv12 h64 h_v29 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying dropping h_v29 h_v31 hinv12 s12 v29 v31
  case_done hinv13 hG with h_v32 in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21

/-- logos's `__eo_prog_bv_merge_sign_extend_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bv_merge_sign_extend_1 x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_merge_sign_extend_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_merge_sign_extend_1
  unfold EoCases.__eo_prog_bv_merge_sign_extend_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_merge_sign_extend_1 x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_merge_sign_extend_1.case_0

theorem eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1 s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bv_merge_sign_extend_1 x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_merge_sign_extend_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_merge_sign_extend_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by scalar_tac) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v24 h_v25 dropping h_a5 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_same v25 a3 with h_v25 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v22 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with CtorSpec.eo__2b.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v29 h_v31 h_v32 dropping h_v22 h_v24 h_v25 h_v26 h_v28 hinv5 s5 v22 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_same v32 a1 with h_v32 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v29 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with CtorSpec.eo__2b.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v36 h_v38 h_v39 dropping h_v29 h_v31 h_v32 h_v33 h_v35 hinv6 s6 v29 v31 v32 v33 v35
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  pat_same v39 a2 with h_v39 h_a2 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v41, s8, hinv8, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v36 dropping h_v38 h_v39 h_v40 hinv7 s7 v38 v39 v40
  pat_same v36 v41 with h_v36 h_v41 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v42, s9, hinv9, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v36 h_v41 hinv8 s8 v36 v41
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo_sign_5fextend.construct s9 e_v43 (by rw [he_v43]; rfl) h_a1 hinv9 h64 as ⟨v43, s10, hinv10, h_v43⟩ growing hG carrying h_a0 h_a2 h_a3 h_v42 dropping h_a1 he_v43 hinv9 e_v43 s9
  step as ⟨e_v44, he_v44⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s10 e_v44 (by rw [he_v44]; rfl) h_a2 hinv10 h64 as ⟨v44, s11, hinv11, h_v44⟩ growing hG carrying h_a0 h_a3 h_v42 h_v43 dropping h_a2 he_v44 hinv10 e_v44 s10
  store_step with Store.apply_rep s11 v44 a0 _ _ hinv11 h64 h_v44 h_a0 (by ns_tac) (by ns_tac) as ⟨v45, s12, hinv12, h_v45⟩ growing hG carrying h_a0 h_a3 h_v42 h_v43 dropping h_v44 hinv11 s11 v44
  store_step with Store.apply_rep s12 v43 v45 _ _ hinv12 h64 h_v43 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s13, hinv13, h_v46⟩ growing hG carrying h_a0 h_a3 h_v42 dropping h_v43 h_v45 hinv12 s12 v43 v45
  store_step with Store.apply_rep s13 v42 v46 _ _ hinv13 h64 h_v42 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s14, hinv14, h_v47⟩ growing hG carrying h_a0 h_a3 dropping h_v42 h_v46 hinv13 s13 v42 v46
  step as ⟨e_v48, he_v48⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s14 e_v48 (by rw [he_v48]; rfl) h_a3 hinv14 h64 as ⟨v48, s15, hinv15, h_v48⟩ growing hG carrying h_a0 h_v47 dropping h_a3 he_v48 hinv14 e_v48 s14
  store_step with Store.apply_rep s15 v48 a0 _ _ hinv15 h64 h_v48 h_a0 (by ns_tac) (by ns_tac) as ⟨v49, s16, hinv16, h_v49⟩ growing hG carrying h_v47 dropping h_a0 h_v48 hinv15 s15 v48
  store_step with Store.apply_rep s16 v47 v49 _ _ hinv16 h64 h_v47 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s17, hinv17, h_v50⟩ growing hG carrying dropping h_v47 h_v49 hinv16 s16 v47 v49
  case_done hinv17 hG with h_v50 in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v38 hn_v39

/-- logos's `__eo_prog_bv_merge_sign_extend_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_bv_merge_sign_extend_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_merge_sign_extend_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_merge_sign_extend_2
  unfold EoCases.__eo_prog_bv_merge_sign_extend_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_merge_sign_extend_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_merge_sign_extend_2.case_0

theorem eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_bv_merge_sign_extend_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_mult_pow2_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_mult_pow2_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo_int_2eispow2.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_same v11 a4 with h_v11 h_a4 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v18 h_v20 h_v21 dropping h_a8 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_same v21 a5 with h_v21 h_a5 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v18 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v24 h_v25 dropping h_v18 h_v20 h_v21 h_v22 hinv4 s4 v18 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_same v25 a4 with h_v25 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v28, x_v28, h_v28⟩ else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v28 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v30 as ⟨v33, v34, x_v33, x_v34, h_v33, h_v34, hn_v33, hn_v34⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v31 h_v33 h_v34 dropping h_a9 h_v24 h_v25 h_v26 h_v28 h_v30 hinv5 s5 v24 v25 v26 v28 v30
  pat_same v33 v35 with h_v33 h_v35 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_same v34 a6 with h_v34 h_a6 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v31 as ⟨v37, v38, x_v37, x_v38, h_v37, h_v38, hn_v37, hn_v38⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v37 as ⟨v40, v41, x_v40, x_v41, h_v40, h_v41, hn_v40, hn_v41⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo__2d.constant s6 hinv6 h64 as ⟨v42, s7, hinv7, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v38 h_v40 h_v41 dropping h_v31 h_v33 h_v34 h_v35 h_v37 hinv6 s6 v31 v33 v34 v35 v37
  pat_same v40 v42 with h_v40 h_v42 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v44 as ⟨v47, v48, x_v47, x_v48, h_v47, h_v48, hn_v47, hn_v48⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo__2d.constant s7 hinv7 h64 as ⟨v49, s8, hinv8, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v38 h_v45 h_v47 h_v48 dropping h_v40 h_v41 h_v42 h_v44 hinv7 s7 v40 v41 v42 v44
  pat_same v47 v49 with h_v47 h_v49 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_same v48 a3 with h_v48 h_a3 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_unapply h_v45 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s8 hinv8 h64 as ⟨v53, s9, hinv9, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v38 h_v51 h_v52 dropping h_v45 h_v47 h_v48 h_v49 hinv8 s8 v45 v47 v48 v49
  pat_same v51 v53 with h_v51 h_v53 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  pat_same v52 a4 with h_v52 h_a4 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 1#u32 (1) (by scalar_tac) hinv9 h64 as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v38 dropping h_v51 h_v52 h_v53 hinv9 s9 v51 v52 v53
  pat_same v38 v54 with h_v38 h_v54 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_1.case_0
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v38 h_v54 hinv10 s10 v38 v54
  store_step with CtorSpec.eo_bvmul.constant s11 hinv11 h64 as ⟨v56, s12, hinv12, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v55 dropping hinv11 s11
  store_step with CtorSpec.eo_bvmul.constant s12 hinv12 h64 as ⟨v57, s13, hinv13, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v55 h_v56 dropping hinv12 s12
  store_step with Store.apply_rep s13 v57 a2 _ _ hinv13 h64 h_v57 h_a2 (by ns_tac) (by ns_tac) as ⟨v58, s14, hinv14, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v55 h_v56 dropping h_v57 hinv13 s13 v57
  store_step with CtorSpec.eo_bvmul.constant s14 hinv14 h64 as ⟨v59, s15, hinv15, h_v59⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v55 h_v56 h_v58 dropping hinv14 s14
  step as ⟨e_v60, he_v60⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s15 e_v60 (by rw [he_v60]; rfl) h_a3 hinv15 h64 as ⟨v60, s16, hinv16, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_v55 h_v56 h_v58 h_v59 dropping h_a3 he_v60 hinv15 e_v60 s15
  store_step with Store.apply_rep s16 v60 a4 _ _ hinv16 h64 h_v60 h_a4 (by ns_tac) (by ns_tac) as ⟨v61, s17, hinv17, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v55 h_v56 h_v58 h_v59 dropping h_a4 h_v60 hinv16 s16 v60
  store_step with Store.apply_rep s17 v59 v61 _ _ hinv17 h64 h_v59 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s18, hinv18, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v55 h_v56 h_v58 dropping h_v59 h_v61 hinv17 s17 v59 v61
  store_step with Store.apply_rep s18 v62 a1 _ _ hinv18 h64 h_v62 h_a1 (by ns_tac) (by ns_tac) as ⟨v63, s19, hinv19, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v55 h_v56 h_v58 dropping h_v62 hinv18 s18 v62
  store_step with Store.apply_rep s19 v58 v63 _ _ hinv19 h64 h_v58 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s20, hinv20, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v55 h_v56 dropping h_v58 h_v63 hinv19 s19 v58 v63
  step as ⟨e_v65, he_v65⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s20 e_v65 (by rw [he_v65]; rfl) h_v56 h_a0 h_v64 hinv20 h64 (hG.rem hrem) op_not_left_eo_bvmul as ⟨v65, s21, hinv21, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v55 dropping h_v56 h_v64 he_v65 hinv20 e_v65 s20 v56 v64
  store_step with Store.apply_mk_rep s21 v55 v65 _ _ hinv21 h64 h_v55 h_v65 as ⟨v66, s22, hinv22, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 dropping h_v55 h_v65 hinv21 s21 v55 v65
  store_step with CtorSpec.eo_concat.constant s22 hinv22 h64 as ⟨v67, s23, hinv23, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v66 dropping hinv22 s22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by scalar_tac) hinv23 h64 as ⟨v68, s24, hinv24, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v66 h_v67 dropping hinv23 s23
  step as ⟨e_v69, he_v69⟩
  store_step with CtorSpec.eo_extract.construct s24 e_v69 (by rw [he_v69]; rfl) h_a6 h_v68 hinv24 h64 as ⟨v69, s25, hinv25, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v66 h_v67 dropping h_a6 h_v68 he_v69 hinv24 e_v69 s24 v68
  store_step with CtorSpec.eo_bvmul.constant s25 hinv25 h64 as ⟨v70, s26, hinv26, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v66 h_v67 h_v69 dropping hinv25 s25
  store_step with CtorSpec.eo_bvmul.constant s26 hinv26 h64 as ⟨v71, s27, hinv27, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v66 h_v67 h_v69 h_v70 dropping hinv26 s26
  store_step with CtorSpec.eo_bvmul.constant s27 hinv27 h64 as ⟨v72, s28, hinv28, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v66 h_v67 h_v69 h_v70 h_v71 dropping hinv27 s27
  store_step with Store.apply_rep s28 v72 a2 _ _ hinv28 h64 h_v72 h_a2 (by ns_tac) (by ns_tac) as ⟨v73, s29, hinv29, h_v73⟩ growing hG carrying h_a0 h_a1 h_a5 h_v66 h_v67 h_v69 h_v70 h_v71 dropping h_a2 h_v72 hinv28 s28 v72
  store_step with Store.apply_rep s29 v73 a1 _ _ hinv29 h64 h_v73 h_a1 (by ns_tac) (by ns_tac) as ⟨v74, s30, hinv30, h_v74⟩ growing hG carrying h_a0 h_a5 h_v66 h_v67 h_v69 h_v70 h_v71 dropping h_a1 h_v73 hinv29 s29 v73
  step as ⟨e_v75, he_v75⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s30 e_v75 (by rw [he_v75]; rfl) h_v71 h_a0 h_v74 hinv30 h64 (hG.rem hrem) op_not_left_eo_bvmul as ⟨v75, s31, hinv31, h_v75⟩ growing hG carrying h_a5 h_v66 h_v67 h_v69 h_v70 dropping h_a0 h_v71 h_v74 he_v75 hinv30 e_v75 s30 v71 v74
  step as ⟨e_v76, he_v76⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s31 e_v76 (by rw [he_v76]; rfl) h_v70 h_v75 hinv31 h64 (hG.rem hrem) op_not_left_eo_bvmul op_nil_apply_eo_bvmul as ⟨v76, s32, hinv32, h_v76⟩ growing hG carrying h_a5 h_v66 h_v67 h_v69 dropping h_v70 h_v75 he_v76 hinv31 e_v76 s31 v70 v75
  store_step with Store.apply_mk_rep s32 v69 v76 _ _ hinv32 h64 h_v69 h_v76 as ⟨v77, s33, hinv33, h_v77⟩ growing hG carrying h_a5 h_v66 h_v67 dropping h_v69 h_v76 hinv32 s32 v69 v76
  store_step with Store.apply_mk_rep s33 v67 v77 _ _ hinv33 h64 h_v67 h_v77 as ⟨v78, s34, hinv34, h_v78⟩ growing hG carrying h_a5 h_v66 dropping h_v67 h_v77 hinv33 s33 v67 v77
  store_step with CtorSpec.eo_concat.constant s34 hinv34 h64 as ⟨v79, s35, hinv35, h_v79⟩ growing hG carrying h_a5 h_v66 h_v78 dropping hinv34 s34
  step as ⟨e_v80, he_v80⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s35 e_v80 (by rw [he_v80]; rfl) h_a5 hinv35 h64 as ⟨v80, s36, hinv36, h_v80⟩ growing hG carrying h_v66 h_v78 h_v79 dropping h_a5 he_v80 hinv35 e_v80 s35
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s36 0#u32 (0) (by scalar_tac) hinv36 h64 as ⟨v81, s37, hinv37, h_v81⟩ growing hG carrying h_v66 h_v78 h_v79 h_v80 dropping hinv36 s36
  store_step with Store.apply_rep s37 v80 v81 _ _ hinv37 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s38, hinv38, h_v82⟩ growing hG carrying h_v66 h_v78 h_v79 dropping h_v80 h_v81 hinv37 s37 v80 v81
  store_step with Store.apply_rep s38 v79 v82 _ _ hinv38 h64 h_v79 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s39, hinv39, h_v83⟩ growing hG carrying h_v66 h_v78 dropping h_v79 h_v82 hinv38 s38 v79 v82
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s39 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv39 h64 as ⟨v84, s40, hinv40, h_v84⟩ growing hG carrying h_v66 h_v78 h_v83 dropping hinv39 s39
  store_step with Store.apply_rep s40 v83 v84 _ _ hinv40 h64 h_v83 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s41, hinv41, h_v85⟩ growing hG carrying h_v66 h_v78 dropping h_v83 h_v84 hinv40 s40 v83 v84
  store_step with Store.apply_mk_rep s41 v78 v85 _ _ hinv41 h64 h_v78 h_v85 as ⟨v86, s42, hinv42, h_v86⟩ growing hG carrying h_v66 dropping h_v78 h_v85 hinv41 s41 v78 v85
  store_step with Store.apply_mk_rep s42 v66 v86 _ _ hinv42 h64 h_v66 h_v86 as ⟨v87, s43, hinv43, h_v87⟩ growing hG carrying dropping h_v66 h_v86 hinv42 s42 v66 v86
  case_done hinv43 hG with h_v87 in EoCases.__eo_prog_bv_mult_pow2_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v30 hn_v31 hn_v33 hn_v34 hn_v37 hn_v38 hn_v40 hn_v41 hn_v44 hn_v45 hn_v47 hn_v48 hn_v51 hn_v52

/-- logos's `__eo_prog_bv_mult_pow2_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) :
    __eo_prog_bv_mult_pow2_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_mult_pow2_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_mult_pow2_1
  unfold EoCases.__eo_prog_bv_mult_pow2_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) :
    body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_mult_pow2_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9)]
  unfold body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_bv_mult_pow2_1.case_0

theorem eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9
  unfold eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (fun s' t => Represents.rep s' t (__eo_prog_bv_mult_pow2_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_mult_pow2_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_mult_pow2_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo_int_2eispow2.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__2d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v18 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s3 hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 h_v15 h_v21 h_v22 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v21 v23 with h_v21 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v22 a3 with h_v22 h_a3 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v15 a4 with h_v15 h_a4 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a8 h_a9 h_v4 dropping h_v15 h_v21 h_v22 h_v23 hinv4 s4 v15 v21 v22 v23
  pat_same v4 v24 with h_v4 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v26, x_v26, h_v26⟩ else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v26 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v29 h_v31 h_v32 dropping h_a8 h_v24 h_v26 h_v28 h_v4 hinv5 s5 v24 v26 v28 v4
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v32 a5 with h_v32 h_a5 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v29 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v35 h_v36 dropping h_v29 h_v31 h_v32 h_v33 hinv6 s6 v29 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v36 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__2d.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v40 h_v42 h_v43 dropping h_v35 h_v36 h_v37 h_v39 hinv7 s7 v35 v36 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s8 hinv8 h64 as ⟨v48, s9, hinv9, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a9 h_v40 h_v46 h_v47 dropping h_v42 h_v43 h_v44 hinv8 s8 v42 v43 v44
  pat_same v46 v48 with h_v46 h_v48 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v47 a3 with h_v47 h_a3 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v40 a4 with h_v40 h_a4 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v50, x_v50, h_v50⟩ else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v50 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v57, s10, hinv10, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v53 h_v55 h_v56 dropping h_a9 h_v40 h_v46 h_v47 h_v48 h_v50 h_v52 hinv9 s9 v40 v46 v47 v48 v50 v52
  pat_same v55 v57 with h_v55 h_v57 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v56 a6 with h_v56 h_a6 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v53 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v59 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v64, s11, hinv11, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v60 h_v62 h_v63 dropping h_v53 h_v55 h_v56 h_v57 h_v59 hinv10 s10 v53 v55 v56 v57 v59
  pat_same v62 v64 with h_v62 h_v64 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v63 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v71, s12, hinv12, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v60 h_v67 h_v69 h_v70 dropping h_v62 h_v63 h_v64 h_v66 hinv11 s11 v62 v63 v64 v66
  pat_same v69 v71 with h_v69 h_v71 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v70 a3 with h_v70 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v67 as ⟨v73, v74, x_v73, x_v74, h_v73, h_v74, hn_v73, hn_v74⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s12 hinv12 h64 as ⟨v75, s13, hinv13, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v60 h_v73 h_v74 dropping h_v67 h_v69 h_v70 h_v71 hinv12 s12 v67 v69 v70 v71
  pat_same v73 v75 with h_v73 h_v75 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v74 as ⟨v77, v78, x_v77, x_v78, h_v77, h_v78, hn_v77, hn_v78⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v77 as ⟨v80, v81, x_v80, x_v81, h_v80, h_v81, hn_v80, hn_v81⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__2d.constant s13 hinv13 h64 as ⟨v82, s14, hinv14, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v60 h_v78 h_v80 h_v81 dropping h_v73 h_v74 h_v75 h_v77 hinv13 s13 v73 v74 v75 v77
  pat_same v80 v82 with h_v80 h_v82 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_unapply h_v81 as ⟨v84, v85, x_v84, x_v85, h_v84, h_v85, hn_v84, hn_v85⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s14 hinv14 h64 as ⟨v86, s15, hinv15, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v60 h_v78 h_v84 h_v85 dropping h_v80 h_v81 h_v82 hinv14 s14 v80 v81 v82
  pat_same v84 v86 with h_v84 h_v86 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v85 a3 with h_v85 h_a3 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  pat_same v78 a4 with h_v78 h_a4 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 1#u32 (1) (by scalar_tac) hinv15 h64 as ⟨v87, s16, hinv16, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v60 dropping h_v78 h_v84 h_v85 h_v86 hinv15 s15 v78 v84 v85 v86
  pat_same v60 v87 with h_v60 h_v87 using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_mult_pow2_2.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v88, s17, hinv17, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v60 h_v87 hinv16 s16 v60 v87
  store_step with CtorSpec.eo_bvmul.constant s17 hinv17 h64 as ⟨v89, s18, hinv18, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v88 dropping hinv17 s17
  store_step with CtorSpec.eo_bvmul.constant s18 hinv18 h64 as ⟨v90, s19, hinv19, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v88 h_v89 dropping hinv18 s18
  store_step with Store.apply_rep s19 v90 a2 _ _ hinv19 h64 h_v90 h_a2 (by ns_tac) (by ns_tac) as ⟨v91, s20, hinv20, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v88 h_v89 dropping h_v90 hinv19 s19 v90
  store_step with CtorSpec.eo_bvmul.constant s20 hinv20 h64 as ⟨v92, s21, hinv21, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v88 h_v89 h_v91 dropping hinv20 s20
  step as ⟨e_v93, he_v93⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s21 e_v93 (by rw [he_v93]; rfl) h_a3 hinv21 h64 as ⟨v93, s22, hinv22, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_v88 h_v89 h_v91 h_v92 dropping h_a3 he_v93 hinv21 e_v93 s21
  store_step with Store.apply_rep s22 v93 a4 _ _ hinv22 h64 h_v93 h_a4 (by ns_tac) (by ns_tac) as ⟨v94, s23, hinv23, h_v94⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v88 h_v89 h_v91 h_v92 dropping h_a4 h_v93 hinv22 s22 v93
  store_step with Store.apply_rep s23 v92 v94 _ _ hinv23 h64 h_v92 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s24, hinv24, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v88 h_v89 h_v91 dropping h_v92 h_v94 hinv23 s23 v92 v94
  store_step with Store.apply_rep s24 v95 a1 _ _ hinv24 h64 h_v95 h_a1 (by ns_tac) (by ns_tac) as ⟨v96, s25, hinv25, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v88 h_v89 h_v91 dropping h_v95 hinv24 s24 v95
  store_step with Store.apply_rep s25 v91 v96 _ _ hinv25 h64 h_v91 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s26, hinv26, h_v97⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v88 h_v89 dropping h_v91 h_v96 hinv25 s25 v91 v96
  step as ⟨e_v98, he_v98⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s26 e_v98 (by rw [he_v98]; rfl) h_v89 h_a0 h_v97 hinv26 h64 (hG.rem hrem) op_not_left_eo_bvmul as ⟨v98, s27, hinv27, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v88 dropping h_v89 h_v97 he_v98 hinv26 e_v98 s26 v89 v97
  store_step with Store.apply_mk_rep s27 v88 v98 _ _ hinv27 h64 h_v88 h_v98 as ⟨v99, s28, hinv28, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 dropping h_v88 h_v98 hinv27 s27 v88 v98
  store_step with CtorSpec.eo_concat.constant s28 hinv28 h64 as ⟨v100, s29, hinv29, h_v100⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v99 dropping hinv28 s28
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v101, s30, hinv30, h_v101⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_v99 h_v100 dropping hinv29 s29
  step as ⟨e_v102, he_v102⟩
  store_step with CtorSpec.eo_extract.construct s30 e_v102 (by rw [he_v102]; rfl) h_a6 h_v101 hinv30 h64 as ⟨v102, s31, hinv31, h_v102⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v99 h_v100 dropping h_a6 h_v101 he_v102 hinv30 e_v102 s30 v101
  store_step with CtorSpec.eo_bvneg.constant s31 hinv31 h64 as ⟨v103, s32, hinv32, h_v103⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v99 h_v100 h_v102 dropping hinv31 s31
  store_step with CtorSpec.eo_bvmul.constant s32 hinv32 h64 as ⟨v104, s33, hinv33, h_v104⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v99 h_v100 h_v102 h_v103 dropping hinv32 s32
  store_step with CtorSpec.eo_bvmul.constant s33 hinv33 h64 as ⟨v105, s34, hinv34, h_v105⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v99 h_v100 h_v102 h_v103 h_v104 dropping hinv33 s33
  store_step with CtorSpec.eo_bvmul.constant s34 hinv34 h64 as ⟨v106, s35, hinv35, h_v106⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v99 h_v100 h_v102 h_v103 h_v104 h_v105 dropping hinv34 s34
  store_step with Store.apply_rep s35 v106 a2 _ _ hinv35 h64 h_v106 h_a2 (by ns_tac) (by ns_tac) as ⟨v107, s36, hinv36, h_v107⟩ growing hG carrying h_a0 h_a1 h_a5 h_v99 h_v100 h_v102 h_v103 h_v104 h_v105 dropping h_a2 h_v106 hinv35 s35 v106
  store_step with Store.apply_rep s36 v107 a1 _ _ hinv36 h64 h_v107 h_a1 (by ns_tac) (by ns_tac) as ⟨v108, s37, hinv37, h_v108⟩ growing hG carrying h_a0 h_a5 h_v99 h_v100 h_v102 h_v103 h_v104 h_v105 dropping h_a1 h_v107 hinv36 s36 v107
  step as ⟨e_v109, he_v109⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s37 e_v109 (by rw [he_v109]; rfl) h_v105 h_a0 h_v108 hinv37 h64 (hG.rem hrem) op_not_left_eo_bvmul as ⟨v109, s38, hinv38, h_v109⟩ growing hG carrying h_a5 h_v99 h_v100 h_v102 h_v103 h_v104 dropping h_a0 h_v105 h_v108 he_v109 hinv37 e_v109 s37 v105 v108
  step as ⟨e_v110, he_v110⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s38 e_v110 (by rw [he_v110]; rfl) h_v104 h_v109 hinv38 h64 (hG.rem hrem) op_not_left_eo_bvmul op_nil_apply_eo_bvmul as ⟨v110, s39, hinv39, h_v110⟩ growing hG carrying h_a5 h_v99 h_v100 h_v102 h_v103 dropping h_v104 h_v109 he_v110 hinv38 e_v110 s38 v104 v109
  store_step with Store.apply_mk_rep s39 v103 v110 _ _ hinv39 h64 h_v103 h_v110 as ⟨v111, s40, hinv40, h_v111⟩ growing hG carrying h_a5 h_v99 h_v100 h_v102 dropping h_v103 h_v110 hinv39 s39 v103 v110
  store_step with Store.apply_mk_rep s40 v102 v111 _ _ hinv40 h64 h_v102 h_v111 as ⟨v112, s41, hinv41, h_v112⟩ growing hG carrying h_a5 h_v99 h_v100 dropping h_v102 h_v111 hinv40 s40 v102 v111
  store_step with Store.apply_mk_rep s41 v100 v112 _ _ hinv41 h64 h_v100 h_v112 as ⟨v113, s42, hinv42, h_v113⟩ growing hG carrying h_a5 h_v99 dropping h_v100 h_v112 hinv41 s41 v100 v112
  store_step with CtorSpec.eo_concat.constant s42 hinv42 h64 as ⟨v114, s43, hinv43, h_v114⟩ growing hG carrying h_a5 h_v99 h_v113 dropping hinv42 s42
  step as ⟨e_v115, he_v115⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s43 e_v115 (by rw [he_v115]; rfl) h_a5 hinv43 h64 as ⟨v115, s44, hinv44, h_v115⟩ growing hG carrying h_v99 h_v113 h_v114 dropping h_a5 he_v115 hinv43 e_v115 s43
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by scalar_tac) hinv44 h64 as ⟨v116, s45, hinv45, h_v116⟩ growing hG carrying h_v99 h_v113 h_v114 h_v115 dropping hinv44 s44
  store_step with Store.apply_rep s45 v115 v116 _ _ hinv45 h64 h_v115 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s46, hinv46, h_v117⟩ growing hG carrying h_v99 h_v113 h_v114 dropping h_v115 h_v116 hinv45 s45 v115 v116
  store_step with Store.apply_rep s46 v114 v117 _ _ hinv46 h64 h_v114 h_v117 (by ns_tac) (by ns_tac) as ⟨v118, s47, hinv47, h_v118⟩ growing hG carrying h_v99 h_v113 dropping h_v114 h_v117 hinv46 s46 v114 v117
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s47 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv47 h64 as ⟨v119, s48, hinv48, h_v119⟩ growing hG carrying h_v99 h_v113 h_v118 dropping hinv47 s47
  store_step with Store.apply_rep s48 v118 v119 _ _ hinv48 h64 h_v118 h_v119 (by ns_tac) (by ns_tac) as ⟨v120, s49, hinv49, h_v120⟩ growing hG carrying h_v99 h_v113 dropping h_v118 h_v119 hinv48 s48 v118 v119
  store_step with Store.apply_mk_rep s49 v113 v120 _ _ hinv49 h64 h_v113 h_v120 as ⟨v121, s50, hinv50, h_v121⟩ growing hG carrying h_v99 dropping h_v113 h_v120 hinv49 s49 v113 v120
  store_step with Store.apply_mk_rep s50 v99 v121 _ _ hinv50 h64 h_v99 h_v121 as ⟨v122, s51, hinv51, h_v122⟩ growing hG carrying dropping h_v121 h_v99 hinv50 s50 v121 v99
  case_done hinv51 hG with h_v122 in EoCases.__eo_prog_bv_mult_pow2_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18 hn_v21 hn_v22 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v52 hn_v53 hn_v55 hn_v56 hn_v59 hn_v60 hn_v62 hn_v63 hn_v66 hn_v67 hn_v69 hn_v70 hn_v73 hn_v74 hn_v77 hn_v78 hn_v80 hn_v81 hn_v84 hn_v85

/-- logos's `__eo_prog_bv_mult_pow2_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) :
    __eo_prog_bv_mult_pow2_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_mult_pow2_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_mult_pow2_2
  unfold EoCases.__eo_prog_bv_mult_pow2_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) :
    body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_mult_pow2_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9)]
  unfold body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_bv_mult_pow2_2.case_0

theorem eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9
  unfold eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (fun s' t => Represents.rep s' t (__eo_prog_bv_mult_pow2_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_mult_pow2_2b.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_mult_pow2_2b.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo_int_2eispow2.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__2d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v18 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s3 hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v15 h_v21 h_v22 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v21 v23 with h_v21 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v22 a1 with h_v22 h_a1 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v15 h_v21 h_v22 h_v23 hinv4 s4 v15 v21 v22 v23
  pat_same v4 v24 with h_v4 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v26, x_v26, h_v26⟩ else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v26 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v29 h_v31 h_v32 dropping h_a6 h_v24 h_v26 h_v28 h_v4 hinv5 s5 v24 v26 v28 v4
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v29 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v35 h_v36 dropping h_v29 h_v31 h_v32 h_v33 hinv6 s6 v29 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v36 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__2d.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v40 h_v42 h_v43 dropping h_v35 h_v36 h_v37 h_v39 hinv7 s7 v35 v36 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s8 hinv8 h64 as ⟨v48, s9, hinv9, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v40 h_v46 h_v47 dropping h_v42 h_v43 h_v44 hinv8 s8 v42 v43 v44
  pat_same v46 v48 with h_v46 h_v48 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v47 a1 with h_v47 h_a1 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v40 a2 with h_v40 h_a2 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v50, x_v50, h_v50⟩ else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v50 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v57, s10, hinv10, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v53 h_v55 h_v56 dropping h_a7 h_v40 h_v46 h_v47 h_v48 h_v50 h_v52 hinv9 s9 v40 v46 v47 v48 v50 v52
  pat_same v55 v57 with h_v55 h_v57 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v56 a4 with h_v56 h_a4 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v53 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v59 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v64, s11, hinv11, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v60 h_v62 h_v63 dropping h_v53 h_v55 h_v56 h_v57 h_v59 hinv10 s10 v53 v55 v56 v57 v59
  pat_same v62 v64 with h_v62 h_v64 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v63 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v71, s12, hinv12, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v60 h_v67 h_v69 h_v70 dropping h_v62 h_v63 h_v64 h_v66 hinv11 s11 v62 v63 v64 v66
  pat_same v69 v71 with h_v69 h_v71 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v70 a1 with h_v70 h_a1 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v67 as ⟨v73, v74, x_v73, x_v74, h_v73, h_v74, hn_v73, hn_v74⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s12 hinv12 h64 as ⟨v75, s13, hinv13, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v60 h_v73 h_v74 dropping h_v67 h_v69 h_v70 h_v71 hinv12 s12 v67 v69 v70 v71
  pat_same v73 v75 with h_v73 h_v75 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v74 as ⟨v77, v78, x_v77, x_v78, h_v77, h_v78, hn_v77, hn_v78⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v77 as ⟨v80, v81, x_v80, x_v81, h_v80, h_v81, hn_v80, hn_v81⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__2d.constant s13 hinv13 h64 as ⟨v82, s14, hinv14, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v60 h_v78 h_v80 h_v81 dropping h_v73 h_v74 h_v75 h_v77 hinv13 s13 v73 v74 v75 v77
  pat_same v80 v82 with h_v80 h_v82 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_unapply h_v81 as ⟨v84, v85, x_v84, x_v85, h_v84, h_v85, hn_v84, hn_v85⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s14 hinv14 h64 as ⟨v86, s15, hinv15, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v60 h_v78 h_v84 h_v85 dropping h_v80 h_v81 h_v82 hinv14 s14 v80 v81 v82
  pat_same v84 v86 with h_v84 h_v86 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v85 a1 with h_v85 h_a1 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  pat_same v78 a2 with h_v78 h_a2 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 1#u32 (1) (by scalar_tac) hinv15 h64 as ⟨v87, s16, hinv16, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v60 dropping h_v78 h_v84 h_v85 h_v86 hinv15 s15 v78 v84 v85 v86
  pat_same v60 v87 with h_v60 h_v87 using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v88, s17, hinv17, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v60 h_v87 hinv16 s16 v60 v87
  store_step with CtorSpec.eo_bvmul.constant s17 hinv17 h64 as ⟨v89, s18, hinv18, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v88 dropping hinv17 s17
  store_step with Store.apply_rep s18 v89 a0 _ _ hinv18 h64 h_v89 h_a0 (by ns_tac) (by ns_tac) as ⟨v90, s19, hinv19, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v88 dropping h_v89 hinv18 s18 v89
  store_step with CtorSpec.eo_bvmul.constant s19 hinv19 h64 as ⟨v91, s20, hinv20, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v88 h_v90 dropping hinv19 s19
  step as ⟨e_v92, he_v92⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s20 e_v92 (by rw [he_v92]; rfl) h_a1 hinv20 h64 as ⟨v92, s21, hinv21, h_v92⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v88 h_v90 h_v91 dropping h_a1 he_v92 hinv20 e_v92 s20
  store_step with Store.apply_rep s21 v92 a2 _ _ hinv21 h64 h_v92 h_a2 (by ns_tac) (by ns_tac) as ⟨v93, s22, hinv22, h_v93⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 h_v90 h_v91 dropping h_a2 h_v92 hinv21 s21 v92
  store_step with Store.apply_rep s22 v91 v93 _ _ hinv22 h64 h_v91 h_v93 (by ns_tac) (by ns_tac) as ⟨v94, s23, hinv23, h_v94⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 h_v90 dropping h_v91 h_v93 hinv22 s22 v91 v93
  store_step with CtorSpec.eo_bvmul.constant s23 hinv23 h64 as ⟨v95, s24, hinv24, h_v95⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 h_v90 h_v94 dropping hinv23 s23
  store_step with ih.eo__24eo_5ftypeof s24 a0 _ hinv24 h64 (hG.rem hrem) h_a0 as ⟨v96, s25, hinv25, h_v96⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 h_v90 h_v94 h_v95 dropping hinv24 s24
  store_step with ih.eo__24eo_5fnil s25 v95 v96 _ _ hinv25 h64 (hG.rem hrem) h_v95 h_v96 as ⟨v97, s26, hinv26, h_v97⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 h_v90 h_v94 dropping h_v95 h_v96 hinv25 s25 v95 v96
  store_step with Store.apply_mk_rep s26 v94 v97 _ _ hinv26 h64 h_v94 h_v97 as ⟨v98, s27, hinv27, h_v98⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 h_v90 dropping h_v94 h_v97 hinv26 s26 v94 v97
  store_step with Store.apply_mk_rep s27 v90 v98 _ _ hinv27 h64 h_v90 h_v98 as ⟨v99, s28, hinv28, h_v99⟩ growing hG carrying h_a0 h_a3 h_a4 h_v88 dropping h_v90 h_v98 hinv27 s27 v90 v98
  store_step with Store.apply_mk_rep s28 v88 v99 _ _ hinv28 h64 h_v88 h_v99 as ⟨v100, s29, hinv29, h_v100⟩ growing hG carrying h_a0 h_a3 h_a4 dropping h_v88 h_v99 hinv28 s28 v88 v99
  store_step with CtorSpec.eo_concat.constant s29 hinv29 h64 as ⟨v101, s30, hinv30, h_v101⟩ growing hG carrying h_a0 h_a3 h_a4 h_v100 dropping hinv29 s29
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by scalar_tac) hinv30 h64 as ⟨v102, s31, hinv31, h_v102⟩ growing hG carrying h_a0 h_a3 h_a4 h_v100 h_v101 dropping hinv30 s30
  step as ⟨e_v103, he_v103⟩
  store_step with CtorSpec.eo_extract.construct s31 e_v103 (by rw [he_v103]; rfl) h_a4 h_v102 hinv31 h64 as ⟨v103, s32, hinv32, h_v103⟩ growing hG carrying h_a0 h_a3 h_v100 h_v101 dropping h_a4 h_v102 he_v103 hinv31 e_v103 s31 v102
  store_step with CtorSpec.eo_bvneg.constant s32 hinv32 h64 as ⟨v104, s33, hinv33, h_v104⟩ growing hG carrying h_a0 h_a3 h_v100 h_v101 h_v103 dropping hinv32 s32
  store_step with Store.apply_rep s33 v104 a0 _ _ hinv33 h64 h_v104 h_a0 (by ns_tac) (by ns_tac) as ⟨v105, s34, hinv34, h_v105⟩ growing hG carrying h_a3 h_v100 h_v101 h_v103 dropping h_a0 h_v104 hinv33 s33 v104
  store_step with Store.apply_rep s34 v103 v105 _ _ hinv34 h64 h_v103 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s35, hinv35, h_v106⟩ growing hG carrying h_a3 h_v100 h_v101 dropping h_v103 h_v105 hinv34 s34 v103 v105
  store_step with Store.apply_rep s35 v101 v106 _ _ hinv35 h64 h_v101 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s36, hinv36, h_v107⟩ growing hG carrying h_a3 h_v100 dropping h_v101 h_v106 hinv35 s35 v101 v106
  store_step with CtorSpec.eo_concat.constant s36 hinv36 h64 as ⟨v108, s37, hinv37, h_v108⟩ growing hG carrying h_a3 h_v100 h_v107 dropping hinv36 s36
  step as ⟨e_v109, he_v109⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s37 e_v109 (by rw [he_v109]; rfl) h_a3 hinv37 h64 as ⟨v109, s38, hinv38, h_v109⟩ growing hG carrying h_v100 h_v107 h_v108 dropping h_a3 he_v109 hinv37 e_v109 s37
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by scalar_tac) hinv38 h64 as ⟨v110, s39, hinv39, h_v110⟩ growing hG carrying h_v100 h_v107 h_v108 h_v109 dropping hinv38 s38
  store_step with Store.apply_rep s39 v109 v110 _ _ hinv39 h64 h_v109 h_v110 (by ns_tac) (by ns_tac) as ⟨v111, s40, hinv40, h_v111⟩ growing hG carrying h_v100 h_v107 h_v108 dropping h_v109 h_v110 hinv39 s39 v109 v110
  store_step with Store.apply_rep s40 v108 v111 _ _ hinv40 h64 h_v108 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s41, hinv41, h_v112⟩ growing hG carrying h_v100 h_v107 dropping h_v108 h_v111 hinv40 s40 v108 v111
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s41 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv41 h64 as ⟨v113, s42, hinv42, h_v113⟩ growing hG carrying h_v100 h_v107 h_v112 dropping hinv41 s41
  store_step with Store.apply_rep s42 v112 v113 _ _ hinv42 h64 h_v112 h_v113 (by ns_tac) (by ns_tac) as ⟨v114, s43, hinv43, h_v114⟩ growing hG carrying h_v100 h_v107 dropping h_v112 h_v113 hinv42 s42 v112 v113
  store_step with Store.apply_rep s43 v107 v114 _ _ hinv43 h64 h_v107 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s44, hinv44, h_v115⟩ growing hG carrying h_v100 dropping h_v107 h_v114 hinv43 s43 v107 v114
  store_step with Store.apply_mk_rep s44 v100 v115 _ _ hinv44 h64 h_v100 h_v115 as ⟨v116, s45, hinv45, h_v116⟩ growing hG carrying dropping h_v100 h_v115 hinv44 s44 v100 v115
  case_done hinv45 hG with h_v116 in EoCases.__eo_prog_bv_mult_pow2_2b.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18 hn_v21 hn_v22 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v52 hn_v53 hn_v55 hn_v56 hn_v59 hn_v60 hn_v62 hn_v63 hn_v66 hn_v67 hn_v69 hn_v70 hn_v73 hn_v74 hn_v77 hn_v78 hn_v80 hn_v81 hn_v84 hn_v85

/-- logos's `__eo_prog_bv_mult_pow2_2b` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_bv_mult_pow2_2b x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_mult_pow2_2b.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_mult_pow2_2b
  unfold EoCases.__eo_prog_bv_mult_pow2_2b.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_mult_pow2_2b x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_mult_pow2_2b.case_0

theorem eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_bv_mult_pow2_2b x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
