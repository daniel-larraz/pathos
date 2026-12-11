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

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_re_oob.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_re_oob.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_re_oob.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a1 h_a2 h_v21 dropping h_a0 h_v22 hinv6 s6 v22
  store_step with Store.apply_rep s7 v23 a1 _ _ hinv7 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a2 h_v21 dropping h_a1 h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a2 _ _ hinv8 h64 h_v24 h_a2 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_v21 dropping h_a2 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v21 v25 _ _ hinv9 h64 h_v21 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying dropping h_v21 h_v25 hinv9 s9 v21 v25
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_v26 dropping hinv10 s10
  store_step with Store.apply_rep s11 v26 v27 _ _ hinv11 h64 h_v26 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying dropping h_v26 h_v27 hinv11 s11 v26 v27
  case_done hinv12 hG with h_v28 in EoCases.__eo_prog_str_indexof_re_oob.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_str_indexof_re_oob` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_re_oob x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_re_oob.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_re_oob
  unfold EoCases.__eo_prog_str_indexof_re_oob.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_re_oob x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_re_oob.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_re_oob x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_re_oob2.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_re_oob2.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v14 dropping h_v13 h_v15 hinv2 s2 v13 v15
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v11 h_v14 h_v16 hinv3 s3 v11 v14 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_re_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v17 h_v4 hinv4 s4 v17 v4
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a1 h_a2 h_v18 dropping h_a0 h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a2 h_v18 dropping h_a1 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a2 _ _ hinv8 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_v18 dropping h_a2 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying dropping h_v18 h_v22 hinv9 s9 v18 v22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_v23 dropping hinv10 s10
  store_step with Store.apply_rep s11 v23 v24 _ _ hinv11 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying dropping h_v23 h_v24 hinv11 s11 v23 v24
  case_done hinv12 hG with h_v25 in EoCases.__eo_prog_str_indexof_re_oob2.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- logos's `__eo_prog_str_indexof_re_oob2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_re_oob2 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_re_oob2.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_re_oob2
  unfold EoCases.__eo_prog_str_indexof_re_oob2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_re_oob2 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_re_oob2.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_re_oob2 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dself s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_self.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_self.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dself
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a2 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a2 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_indexof_self.case_0
  simp only [ite_true]
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_self.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_v1 h_v2 dropping h_a2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_self.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo_str_2eindexof.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_a1 h_v2 h_v4 dropping hinv2 s2
  store_step with Store.apply_rep s3 v5 a0 _ _ hinv3 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 h_v4 dropping h_v5 hinv3 s3 v5
  store_step with Store.apply_rep s4 v6 a0 _ _ hinv4 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a1 h_v2 h_v4 dropping h_a0 h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v7 a1 _ _ hinv5 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a1 h_v2 h_v4 dropping h_v7 hinv5 s5 v7
  store_step with Store.apply_rep s6 v4 v8 _ _ hinv6 h64 h_v4 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a1 h_v2 dropping h_v4 h_v8 hinv6 s6 v4 v8
  store_step with CtorSpec.eo_str_2eindexof.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a1 h_v2 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_Seq.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a1 h_v2 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a1 h_v2 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with ih.eo__24seq_5fempty s10 v12 _ hinv10 h64 (hG.rem hrem) h_v12 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a1 h_v2 h_v9 h_v10 dropping h_v12 hinv10 s10 v12
  store_step with Store.apply_mk_rep s11 v10 v13 _ _ hinv11 h64 h_v10 h_v13 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a1 h_v2 h_v9 dropping h_v10 h_v13 hinv11 s11 v10 v13
  store_step with CtorSpec.eo_Seq.constant s12 hinv12 h64 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a1 h_v2 h_v9 h_v14 dropping hinv12 s12
  store_step with Store.apply_rep s13 v15 v2 _ _ hinv13 h64 h_v15 h_v2 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a1 h_v9 h_v14 dropping h_v15 h_v2 hinv13 s13 v15 v2
  store_step with ih.eo__24seq_5fempty s14 v16 _ hinv14 h64 (hG.rem hrem) h_v16 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_a1 h_v9 h_v14 dropping h_v16 hinv14 s14 v16
  store_step with Store.apply_mk_rep s15 v14 v17 _ _ hinv15 h64 h_v14 h_v17 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_a1 h_v9 dropping h_v14 h_v17 hinv15 s15 v14 v17
  store_step with Store.apply_mk_rep s16 v18 a1 _ _ hinv16 h64 h_v18 h_a1 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v9 dropping h_a1 h_v18 hinv16 s16 v18
  store_step with Store.apply_mk_rep s17 v9 v19 _ _ hinv17 h64 h_v9 h_v19 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying dropping h_v19 h_v9 hinv17 s17 v19 v9
  case_done hinv18 hG with h_v20 in EoCases.__eo_prog_str_indexof_self.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

/-- logos's `__eo_prog_str_indexof_self` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dself.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_indexof_self x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_self.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_self
  unfold EoCases.__eo_prog_str_indexof_self.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dself s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_self x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dself.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dself
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dself_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_self.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dself_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dself.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dself
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dself s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_self x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dself_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_strip_char_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_strip_char_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v18 h_v20 h_v21 dropping h_a5 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2eprefixof.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v28 a3 with h_v28 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v25 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v18 h_v32 h_v34 h_v35 dropping h_v25 h_v27 h_v28 h_v29 h_v31 hinv5 s5 v25 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v35 a0 with h_v35 h_a0 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v38 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v43, s7, hinv7, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v18 h_v39 h_v41 h_v42 dropping h_v32 h_v34 h_v35 h_v36 h_v38 hinv6 s6 v32 v34 v35 v36 v38
  pat_same v41 v43 with h_v41 h_v43 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v42 a1 with h_v42 h_a1 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v39 a2 with h_v39 h_a2 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with Store.literal_boolean_spec s7 false hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v18 dropping h_v39 h_v41 h_v42 h_v43 hinv7 s7 v39 v41 v42 v43
  pat_same v18 v44 with h_v18 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v46, x_v46, h_v46⟩ else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v46 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v48 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v53, s9, hinv9, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v49 h_v51 h_v52 dropping h_a6 h_v18 h_v44 h_v46 h_v48 hinv8 s8 v18 v44 v46 v48
  pat_same v51 v53 with h_v51 h_v53 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v55 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s9 hinv9 h64 as ⟨v60, s10, hinv10, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v49 h_v56 h_v58 h_v59 dropping h_v51 h_v52 h_v53 h_v55 hinv9 s9 v51 v52 v53 v55
  pat_same v58 v60 with h_v58 h_v60 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v59 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v62 as ⟨v65, v66, x_v65, x_v66, h_v65, h_v66, hn_v65, hn_v66⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v67, s11, hinv11, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v49 h_v56 h_v63 h_v65 h_v66 dropping h_v58 h_v59 h_v60 h_v62 hinv10 s10 v58 v59 v60 v62
  pat_same v65 v67 with h_v65 h_v67 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v66 a0 with h_v66 h_a0 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v63 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_unapply h_v69 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v74, s12, hinv12, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v49 h_v56 h_v70 h_v72 h_v73 dropping h_v63 h_v65 h_v66 h_v67 h_v69 hinv11 s11 v63 v65 v66 v67 v69
  pat_same v72 v74 with h_v72 h_v74 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v73 a1 with h_v73 h_a1 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v70 a2 with h_v70 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  pat_same v56 a3 with h_v56 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with Store.literal_boolean_spec s12 true hinv12 h64 as ⟨v75, s13, hinv13, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v49 dropping h_v56 h_v70 h_v72 h_v73 h_v74 hinv12 s12 v56 v70 v72 v73 v74
  pat_same v49 v75 with h_v49 h_v75 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v76, s14, hinv14, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v49 h_v75 hinv13 s13 v49 v75
  store_step with CtorSpec.eo_str_2eindexof.constant s14 hinv14 h64 as ⟨v77, s15, hinv15, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v76 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v78, s16, hinv16, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v76 h_v77 dropping hinv15 s15
  store_step with Store.apply_rep s16 v78 a0 _ _ hinv16 h64 h_v78 h_a0 (by ns_tac) (by ns_tac) as ⟨v79, s17, hinv17, h_v79⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 h_v77 dropping h_a0 h_v78 hinv16 s16 v78
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v80, s18, hinv18, h_v80⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 h_v77 h_v79 dropping hinv17 s17
  store_step with Store.apply_rep s18 v80 a1 _ _ hinv18 h64 h_v80 h_a1 (by ns_tac) (by ns_tac) as ⟨v81, s19, hinv19, h_v81⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 h_v77 h_v79 dropping h_v80 hinv18 s18 v80
  store_step with Store.apply_rep s19 v81 a2 _ _ hinv19 h64 h_v81 h_a2 (by ns_tac) (by ns_tac) as ⟨v82, s20, hinv20, h_v82⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 h_v77 h_v79 dropping h_v81 hinv19 s19 v81
  store_step with Store.apply_rep s20 v79 v82 _ _ hinv20 h64 h_v79 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s21, hinv21, h_v83⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 h_v77 dropping h_v79 h_v82 hinv20 s20 v79 v82
  store_step with Store.apply_rep s21 v77 v83 _ _ hinv21 h64 h_v77 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s22, hinv22, h_v84⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 dropping h_v77 h_v83 hinv21 s21 v77 v83
  store_step with Store.apply_rep s22 v84 a3 _ _ hinv22 h64 h_v84 h_a3 (by ns_tac) (by ns_tac) as ⟨v85, s23, hinv23, h_v85⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 dropping h_v84 hinv22 s22 v84
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by rfl) hinv23 h64 as ⟨v86, s24, hinv24, h_v86⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 h_v85 dropping hinv23 s23
  store_step with Store.apply_rep s24 v85 v86 _ _ hinv24 h64 h_v85 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s25, hinv25, h_v87⟩ growing hG carrying h_a1 h_a2 h_a3 h_v76 dropping h_v85 h_v86 hinv24 s24 v85 v86
  store_step with Store.apply_rep s25 v76 v87 _ _ hinv25 h64 h_v76 h_v87 (by ns_tac) (by ns_tac) as ⟨v88, s26, hinv26, h_v88⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v76 h_v87 hinv25 s25 v76 v87
  store_step with CtorSpec.eo__2b.constant s26 hinv26 h64 as ⟨v89, s27, hinv27, h_v89⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 dropping hinv26 s26
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s27 1#u32 (1) (by rfl) hinv27 h64 as ⟨v90, s28, hinv28, h_v90⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 h_v89 dropping hinv27 s27
  store_step with Store.apply_rep s28 v89 v90 _ _ hinv28 h64 h_v89 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s29, hinv29, h_v91⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 dropping h_v89 h_v90 hinv28 s28 v89 v90
  store_step with CtorSpec.eo__2b.constant s29 hinv29 h64 as ⟨v92, s30, hinv30, h_v92⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 h_v91 dropping hinv29 s29
  store_step with CtorSpec.eo_str_2eindexof.constant s30 hinv30 h64 as ⟨v93, s31, hinv31, h_v93⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 h_v91 h_v92 dropping hinv30 s30
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s31 hinv31 h64 as ⟨v94, s32, hinv32, h_v94⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 h_v91 h_v92 h_v93 dropping hinv31 s31
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v95, s33, hinv33, h_v95⟩ growing hG carrying h_a1 h_a2 h_a3 h_v88 h_v91 h_v92 h_v93 h_v94 dropping hinv32 s32
  store_step with Store.apply_rep s33 v95 a1 _ _ hinv33 h64 h_v95 h_a1 (by ns_tac) (by ns_tac) as ⟨v96, s34, hinv34, h_v96⟩ growing hG carrying h_a2 h_a3 h_v88 h_v91 h_v92 h_v93 h_v94 dropping h_a1 h_v95 hinv33 s33 v95
  store_step with Store.apply_rep s34 v96 a2 _ _ hinv34 h64 h_v96 h_a2 (by ns_tac) (by ns_tac) as ⟨v97, s35, hinv35, h_v97⟩ growing hG carrying h_a3 h_v88 h_v91 h_v92 h_v93 h_v94 dropping h_a2 h_v96 hinv34 s34 v96
  step as ⟨e_v98, he_v98⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s35 e_v98 (by rw [he_v98]; rfl) h_v94 h_v97 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v98, s36, hinv36, h_v98⟩ growing hG carrying h_a3 h_v88 h_v91 h_v92 h_v93 dropping h_v94 h_v97 he_v98 hinv35 e_v98 s35 v94 v97
  store_step with Store.apply_mk_rep s36 v93 v98 _ _ hinv36 h64 h_v93 h_v98 as ⟨v99, s37, hinv37, h_v99⟩ growing hG carrying h_a3 h_v88 h_v91 h_v92 dropping h_v93 h_v98 hinv36 s36 v93 v98
  store_step with Store.apply_mk_rep s37 v99 a3 _ _ hinv37 h64 h_v99 h_a3 as ⟨v100, s38, hinv38, h_v100⟩ growing hG carrying h_v88 h_v91 h_v92 dropping h_a3 h_v99 hinv37 s37 v99
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by rfl) hinv38 h64 as ⟨v101, s39, hinv39, h_v101⟩ growing hG carrying h_v88 h_v91 h_v92 h_v100 dropping hinv38 s38
  store_step with Store.apply_mk_rep s39 v100 v101 _ _ hinv39 h64 h_v100 h_v101 as ⟨v102, s40, hinv40, h_v102⟩ growing hG carrying h_v88 h_v91 h_v92 dropping h_v100 h_v101 hinv39 s39 v100 v101
  store_step with Store.apply_mk_rep s40 v92 v102 _ _ hinv40 h64 h_v92 h_v102 as ⟨v103, s41, hinv41, h_v103⟩ growing hG carrying h_v88 h_v91 dropping h_v102 h_v92 hinv40 s40 v102 v92
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by rfl) hinv41 h64 as ⟨v104, s42, hinv42, h_v104⟩ growing hG carrying h_v88 h_v91 h_v103 dropping hinv41 s41
  store_step with Store.apply_mk_rep s42 v103 v104 _ _ hinv42 h64 h_v103 h_v104 as ⟨v105, s43, hinv43, h_v105⟩ growing hG carrying h_v88 h_v91 dropping h_v103 h_v104 hinv42 s42 v103 v104
  store_step with Store.apply_mk_rep s43 v91 v105 _ _ hinv43 h64 h_v91 h_v105 as ⟨v106, s44, hinv44, h_v106⟩ growing hG carrying h_v88 dropping h_v105 h_v91 hinv43 s43 v105 v91
  store_step with Store.apply_mk_rep s44 v88 v106 _ _ hinv44 h64 h_v88 h_v106 as ⟨v107, s45, hinv45, h_v107⟩ growing hG carrying dropping h_v106 h_v88 hinv44 s44 v106 v88
  case_done hinv45 hG with h_v107 in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v41 hn_v42 hn_v48 hn_v49 hn_v51 hn_v52 hn_v55 hn_v56 hn_v58 hn_v59 hn_v62 hn_v63 hn_v65 hn_v66 hn_v69 hn_v70 hn_v72 hn_v73

/-- logos's `__eo_prog_str_indexof_strip_char_pre` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_indexof_strip_char_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_strip_char_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_strip_char_pre
  unfold EoCases.__eo_prog_str_indexof_strip_char_pre.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_strip_char_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_indexof_strip_char_pre.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_strip_char_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_same v4 a3 with h_v4 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v14, x_v14, h_v14⟩ else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v14 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 h_v19 h_v20 dropping h_a5 h_v10 h_v11 h_v12 h_v14 h_v16 h_v4 hinv2 s2 v10 v11 v12 v14 v16 v4
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_unapply h_v23 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s3 hinv3 h64 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 h_v24 h_v26 h_v27 dropping h_v19 h_v20 h_v21 h_v23 hinv3 s3 v19 v20 v21 v23
  pat_same v26 v28 with h_v26 h_v28 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_same v27 a1 with h_v27 h_a1 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  pat_same v24 a2 with h_v24 h_a2 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 dropping h_v24 h_v26 h_v27 h_v28 hinv4 s4 v24 v26 v27 v28
  pat_same v17 v29 with h_v17 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v17 h_v29 hinv5 s5 v17 v29
  store_step with CtorSpec.eo_str_2eindexof.constant s6 hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 dropping hinv6 s6
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 dropping hinv7 s7
  store_step with Store.apply_rep s8 v32 a0 _ _ hinv8 h64 h_v32 h_a0 (by ns_tac) (by ns_tac) as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 dropping h_v32 hinv8 s8 v32
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v34, s10, hinv10, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 h_v33 dropping hinv9 s9
  store_step with Store.apply_rep s10 v34 a1 _ _ hinv10 h64 h_v34 h_a1 (by ns_tac) (by ns_tac) as ⟨v35, s11, hinv11, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 h_v33 dropping h_v34 hinv10 s10 v34
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v36, s12, hinv12, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 h_v33 h_v35 dropping hinv11 s11
  store_step with ih.eo__24eo_5ftypeof s12 a0 _ hinv12 h64 (hG.rem hrem) h_a0 as ⟨v37, s13, hinv13, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 h_v33 h_v35 h_v36 dropping hinv12 s12
  store_step with ih.eo__24eo_5fnil s13 v36 v37 _ _ hinv13 h64 (hG.rem hrem) h_v36 h_v37 as ⟨v38, s14, hinv14, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 h_v33 h_v35 dropping h_v36 h_v37 hinv13 s13 v36 v37
  store_step with Store.apply_mk_rep s14 v35 v38 _ _ hinv14 h64 h_v35 h_v38 as ⟨v39, s15, hinv15, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 h_v33 dropping h_v35 h_v38 hinv14 s14 v35 v38
  store_step with Store.apply_mk_rep s15 v33 v39 _ _ hinv15 h64 h_v33 h_v39 as ⟨v40, s16, hinv16, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 h_v31 dropping h_v33 h_v39 hinv15 s15 v33 v39
  store_step with Store.apply_mk_rep s16 v31 v40 _ _ hinv16 h64 h_v31 h_v40 as ⟨v41, s17, hinv17, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 dropping h_v31 h_v40 hinv16 s16 v31 v40
  store_step with Store.apply_mk_rep s17 v41 a2 _ _ hinv17 h64 h_v41 h_a2 as ⟨v42, s18, hinv18, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v30 dropping h_v41 hinv17 s17 v41
  store_step with Store.apply_mk_rep s18 v42 a3 _ _ hinv18 h64 h_v42 h_a3 as ⟨v43, s19, hinv19, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_v30 dropping h_a3 h_v42 hinv18 s18 v42
  store_step with Store.apply_mk_rep s19 v30 v43 _ _ hinv19 h64 h_v30 h_v43 as ⟨v44, s20, hinv20, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v30 h_v43 hinv19 s19 v30 v43
  store_step with CtorSpec.eo__2b.constant s20 hinv20 h64 as ⟨v45, s21, hinv21, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_v44 dropping hinv20 s20
  store_step with CtorSpec.eo_str_2elen.constant s21 hinv21 h64 as ⟨v46, s22, hinv22, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_v44 h_v45 dropping hinv21 s21
  store_step with Store.apply_rep s22 v46 a0 _ _ hinv22 h64 h_v46 h_a0 (by ns_tac) (by ns_tac) as ⟨v47, s23, hinv23, h_v47⟩ growing hG carrying h_a1 h_a2 h_v44 h_v45 dropping h_a0 h_v46 hinv22 s22 v46
  store_step with Store.apply_rep s23 v45 v47 _ _ hinv23 h64 h_v45 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s24, hinv24, h_v48⟩ growing hG carrying h_a1 h_a2 h_v44 dropping h_v45 h_v47 hinv23 s23 v45 v47
  store_step with CtorSpec.eo__2b.constant s24 hinv24 h64 as ⟨v49, s25, hinv25, h_v49⟩ growing hG carrying h_a1 h_a2 h_v44 h_v48 dropping hinv24 s24
  store_step with CtorSpec.eo_str_2eindexof.constant s25 hinv25 h64 as ⟨v50, s26, hinv26, h_v50⟩ growing hG carrying h_a1 h_a2 h_v44 h_v48 h_v49 dropping hinv25 s25
  store_step with Store.apply_rep s26 v50 a1 _ _ hinv26 h64 h_v50 h_a1 (by ns_tac) (by ns_tac) as ⟨v51, s27, hinv27, h_v51⟩ growing hG carrying h_a2 h_v44 h_v48 h_v49 dropping h_a1 h_v50 hinv26 s26 v50
  store_step with Store.apply_rep s27 v51 a2 _ _ hinv27 h64 h_v51 h_a2 (by ns_tac) (by ns_tac) as ⟨v52, s28, hinv28, h_v52⟩ growing hG carrying h_v44 h_v48 h_v49 dropping h_a2 h_v51 hinv27 s27 v51
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s28 0#u32 (0) (by rfl) hinv28 h64 as ⟨v53, s29, hinv29, h_v53⟩ growing hG carrying h_v44 h_v48 h_v49 h_v52 dropping hinv28 s28
  store_step with Store.apply_rep s29 v52 v53 _ _ hinv29 h64 h_v52 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s30, hinv30, h_v54⟩ growing hG carrying h_v44 h_v48 h_v49 dropping h_v52 h_v53 hinv29 s29 v52 v53
  store_step with Store.apply_rep s30 v49 v54 _ _ hinv30 h64 h_v49 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s31, hinv31, h_v55⟩ growing hG carrying h_v44 h_v48 dropping h_v49 h_v54 hinv30 s30 v49 v54
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v56, s32, hinv32, h_v56⟩ growing hG carrying h_v44 h_v48 h_v55 dropping hinv31 s31
  store_step with Store.apply_rep s32 v55 v56 _ _ hinv32 h64 h_v55 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s33, hinv33, h_v57⟩ growing hG carrying h_v44 h_v48 dropping h_v55 h_v56 hinv32 s32 v55 v56
  store_step with Store.apply_rep s33 v48 v57 _ _ hinv33 h64 h_v48 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s34, hinv34, h_v58⟩ growing hG carrying h_v44 dropping h_v48 h_v57 hinv33 s33 v48 v57
  store_step with Store.apply_mk_rep s34 v44 v58 _ _ hinv34 h64 h_v44 h_v58 as ⟨v59, s35, hinv35, h_v59⟩ growing hG carrying dropping h_v44 h_v58 hinv34 s34 v44 v58
  case_done hinv35 hG with h_v59 in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24 hn_v26 hn_v27

/-- logos's `__eo_prog_str_indexof_strip_prefix_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_indexof_strip_prefix_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_strip_prefix_len
  unfold EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_strip_prefix_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_indexof_strip_prefix_len.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_strip_prefix_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_strip_sym_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_strip_sym_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v7 a4 with h_v7 h_a4 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v21, x_v21, h_v21⟩ else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v21 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v23 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v24 h_v26 h_v27 dropping h_a6 h_v17 h_v18 h_v19 h_v21 h_v23 hinv3 s3 v17 v18 v19 v21 v23
  pat_same v26 v28 with h_v26 h_v28 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v30 as ⟨v33, v34, x_v33, x_v34, h_v33, h_v34, hn_v33, hn_v34⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3e_3d.constant s4 hinv4 h64 as ⟨v35, s5, hinv5, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v24 h_v31 h_v33 h_v34 dropping h_v26 h_v27 h_v28 h_v30 hinv4 s4 v26 v27 v28 v30
  pat_same v33 v35 with h_v33 h_v35 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v34 a4 with h_v34 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v24 h_v31 dropping h_v33 h_v34 h_v35 hinv5 s5 v33 v34 v35
  pat_same v31 v36 with h_v31 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v24 dropping h_v31 h_v36 hinv6 s6 v31 v36
  pat_same v24 v37 with h_v24 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v39, x_v39, h_v39⟩ else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v39 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v46, s8, hinv8, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v42 h_v44 h_v45 dropping h_a7 h_v24 h_v37 h_v39 h_v41 hinv7 s7 v24 v37 v39 v41
  pat_same v44 v46 with h_v44 h_v46 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v45 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v48 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3e_3d.constant s8 hinv8 h64 as ⟨v53, s9, hinv9, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v42 h_v49 h_v51 h_v52 dropping h_v44 h_v45 h_v46 h_v48 hinv8 s8 v44 v45 v46 v48
  pat_same v51 v53 with h_v51 h_v53 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s9 hinv9 h64 as ⟨v57, s10, hinv10, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v42 h_v49 h_v55 h_v56 dropping h_v51 h_v52 h_v53 hinv9 s9 v51 v52 v53
  pat_same v55 v57 with h_v55 h_v57 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v56 a1 with h_v56 h_a1 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v49 a4 with h_v49 h_a4 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v42 dropping h_v49 h_v55 h_v56 h_v57 hinv10 s10 v49 v55 v56 v57
  pat_same v42 v58 with h_v42 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v60, x_v60, h_v60⟩ else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v60 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v62 as ⟨v65, v66, x_v65, x_v66, h_v65, h_v66, hn_v65, hn_v66⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v67, s12, hinv12, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v65 h_v66 dropping h_a8 h_v42 h_v58 h_v60 h_v62 hinv11 s11 v42 v58 v60 v62
  pat_same v65 v67 with h_v65 h_v67 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v69 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s12 hinv12 h64 as ⟨v74, s13, hinv13, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v70 h_v72 h_v73 dropping h_v65 h_v66 h_v67 h_v69 hinv12 s12 v65 v66 v67 v69
  pat_same v72 v74 with h_v72 h_v74 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v73 as ⟨v76, v77, x_v76, x_v77, h_v76, h_v77, hn_v76, hn_v77⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v76 as ⟨v79, v80, x_v79, x_v80, h_v79, h_v80, hn_v79, hn_v80⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v79 as ⟨v82, v83, x_v82, x_v83, h_v82, h_v83, hn_v82, hn_v83⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s13 hinv13 h64 as ⟨v84, s14, hinv14, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v70 h_v77 h_v80 h_v82 h_v83 dropping h_v72 h_v73 h_v74 h_v76 h_v79 hinv13 s13 v72 v73 v74 v76 v79
  pat_same v82 v84 with h_v82 h_v84 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v83 a1 with h_v83 h_a1 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v80 a4 with h_v80 h_a4 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_unapply h_v77 as ⟨v86, v87, x_v86, x_v87, h_v86, h_v87, hn_v86, hn_v87⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s14 hinv14 h64 as ⟨v88, s15, hinv15, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v70 h_v86 h_v87 dropping h_v77 h_v80 h_v82 h_v83 h_v84 hinv14 s14 v77 v80 v82 v83 v84
  pat_same v86 v88 with h_v86 h_v88 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v87 a1 with h_v87 h_a1 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  pat_same v70 a2 with h_v70 h_a2 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v89, s16, hinv16, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 dropping h_v70 h_v86 h_v87 h_v88 hinv15 s15 v70 v86 v87 v88
  pat_same v63 v89 with h_v63 h_v89 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v90, s17, hinv17, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v63 h_v89 hinv16 s16 v63 v89
  store_step with CtorSpec.eo_str_2eindexof.constant s17 hinv17 h64 as ⟨v91, s18, hinv18, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v92, s19, hinv19, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 dropping hinv18 s18
  store_step with Store.apply_rep s19 v92 a0 _ _ hinv19 h64 h_v92 h_a0 (by ns_tac) (by ns_tac) as ⟨v93, s20, hinv20, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 dropping h_v92 hinv19 s19 v92
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s20 hinv20 h64 as ⟨v94, s21, hinv21, h_v94⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 h_v93 dropping hinv20 s20
  store_step with Store.apply_rep s21 v94 a1 _ _ hinv21 h64 h_v94 h_a1 (by ns_tac) (by ns_tac) as ⟨v95, s22, hinv22, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 h_v93 dropping h_v94 hinv21 s21 v94
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v96, s23, hinv23, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 h_v93 h_v95 dropping hinv22 s22
  store_step with ih.eo__24eo_5ftypeof s23 a0 _ hinv23 h64 (hG.rem hrem) h_a0 as ⟨v97, s24, hinv24, h_v97⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 h_v93 h_v95 h_v96 dropping hinv23 s23
  store_step with ih.eo__24eo_5fnil s24 v96 v97 _ _ hinv24 h64 (hG.rem hrem) h_v96 h_v97 as ⟨v98, s25, hinv25, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 h_v93 h_v95 dropping h_v96 h_v97 hinv24 s24 v96 v97
  store_step with Store.apply_mk_rep s25 v95 v98 _ _ hinv25 h64 h_v95 h_v98 as ⟨v99, s26, hinv26, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 h_v93 dropping h_v95 h_v98 hinv25 s25 v95 v98
  store_step with Store.apply_mk_rep s26 v93 v99 _ _ hinv26 h64 h_v93 h_v99 as ⟨v100, s27, hinv27, h_v100⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 h_v91 dropping h_v93 h_v99 hinv26 s26 v93 v99
  store_step with Store.apply_mk_rep s27 v91 v100 _ _ hinv27 h64 h_v91 h_v100 as ⟨v101, s28, hinv28, h_v101⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 dropping h_v100 h_v91 hinv27 s27 v100 v91
  store_step with Store.apply_mk_rep s28 v101 a2 _ _ hinv28 h64 h_v101 h_a2 as ⟨v102, s29, hinv29, h_v102⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v90 dropping h_v101 hinv28 s28 v101
  store_step with Store.apply_mk_rep s29 v102 a3 _ _ hinv29 h64 h_v102 h_a3 as ⟨v103, s30, hinv30, h_v103⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v90 dropping h_a3 h_v102 hinv29 s29 v102
  store_step with Store.apply_mk_rep s30 v90 v103 _ _ hinv30 h64 h_v90 h_v103 as ⟨v104, s31, hinv31, h_v104⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 dropping h_v103 h_v90 hinv30 s30 v103 v90
  store_step with CtorSpec.eo__2b.constant s31 hinv31 h64 as ⟨v105, s32, hinv32, h_v105⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v104 dropping hinv31 s31
  store_step with CtorSpec.eo_str_2elen.constant s32 hinv32 h64 as ⟨v106, s33, hinv33, h_v106⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v104 h_v105 dropping hinv32 s32
  store_step with Store.apply_rep s33 v106 a0 _ _ hinv33 h64 h_v106 h_a0 (by ns_tac) (by ns_tac) as ⟨v107, s34, hinv34, h_v107⟩ growing hG carrying h_a1 h_a2 h_a4 h_v104 h_v105 dropping h_a0 h_v106 hinv33 s33 v106
  store_step with Store.apply_rep s34 v105 v107 _ _ hinv34 h64 h_v105 h_v107 (by ns_tac) (by ns_tac) as ⟨v108, s35, hinv35, h_v108⟩ growing hG carrying h_a1 h_a2 h_a4 h_v104 dropping h_v105 h_v107 hinv34 s34 v105 v107
  store_step with CtorSpec.eo__2b.constant s35 hinv35 h64 as ⟨v109, s36, hinv36, h_v109⟩ growing hG carrying h_a1 h_a2 h_a4 h_v104 h_v108 dropping hinv35 s35
  store_step with CtorSpec.eo_str_2eindexof.constant s36 hinv36 h64 as ⟨v110, s37, hinv37, h_v110⟩ growing hG carrying h_a1 h_a2 h_a4 h_v104 h_v108 h_v109 dropping hinv36 s36
  store_step with Store.apply_rep s37 v110 a1 _ _ hinv37 h64 h_v110 h_a1 (by ns_tac) (by ns_tac) as ⟨v111, s38, hinv38, h_v111⟩ growing hG carrying h_a2 h_a4 h_v104 h_v108 h_v109 dropping h_a1 h_v110 hinv37 s37 v110
  store_step with Store.apply_rep s38 v111 a2 _ _ hinv38 h64 h_v111 h_a2 (by ns_tac) (by ns_tac) as ⟨v112, s39, hinv39, h_v112⟩ growing hG carrying h_a4 h_v104 h_v108 h_v109 dropping h_a2 h_v111 hinv38 s38 v111
  store_step with Store.apply_rep s39 v112 a4 _ _ hinv39 h64 h_v112 h_a4 (by ns_tac) (by ns_tac) as ⟨v113, s40, hinv40, h_v113⟩ growing hG carrying h_v104 h_v108 h_v109 dropping h_a4 h_v112 hinv39 s39 v112
  store_step with Store.apply_rep s40 v109 v113 _ _ hinv40 h64 h_v109 h_v113 (by ns_tac) (by ns_tac) as ⟨v114, s41, hinv41, h_v114⟩ growing hG carrying h_v104 h_v108 dropping h_v109 h_v113 hinv40 s40 v109 v113
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by rfl) hinv41 h64 as ⟨v115, s42, hinv42, h_v115⟩ growing hG carrying h_v104 h_v108 h_v114 dropping hinv41 s41
  store_step with Store.apply_rep s42 v114 v115 _ _ hinv42 h64 h_v114 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s43, hinv43, h_v116⟩ growing hG carrying h_v104 h_v108 dropping h_v114 h_v115 hinv42 s42 v114 v115
  store_step with Store.apply_rep s43 v108 v116 _ _ hinv43 h64 h_v108 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s44, hinv44, h_v117⟩ growing hG carrying h_v104 dropping h_v108 h_v116 hinv43 s43 v108 v116
  store_step with Store.apply_mk_rep s44 v104 v117 _ _ hinv44 h64 h_v104 h_v117 as ⟨v118, s45, hinv45, h_v118⟩ growing hG carrying dropping h_v104 h_v117 hinv44 s44 v104 v117
  case_done hinv45 hG with h_v118 in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v23 hn_v24 hn_v26 hn_v27 hn_v30 hn_v31 hn_v33 hn_v34 hn_v41 hn_v42 hn_v44 hn_v45 hn_v48 hn_v49 hn_v51 hn_v52 hn_v55 hn_v56 hn_v62 hn_v63 hn_v65 hn_v66 hn_v69 hn_v70 hn_v72 hn_v73 hn_v76 hn_v77 hn_v79 hn_v80 hn_v82 hn_v83 hn_v86 hn_v87

/-- logos's `__eo_prog_str_indexof_strip_sym_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) :
    __eo_prog_str_indexof_strip_sym_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_strip_sym_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_strip_sym_len
  unfold EoCases.__eo_prog_str_indexof_strip_sym_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_strip_sym_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_indexof_strip_sym_len.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen s1 a0 a1 a2 a3 a4 a5 a6 a7 a8) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_strip_sym_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_is_digit_elim.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_is_digit_elim.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2eis_5fdigit.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v0 v2 _ _ hinv3 h64 h_v0 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 dropping h_v0 h_v2 hinv3 s3 v0 v2
  store_step with CtorSpec.eo_and.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo__3c_3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v3 h_v4 dropping hinv5 s5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 48#u32 (48) (by rfl) hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v3 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v3 h_v4 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v3 h_v4 h_v7 dropping h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v7 v9 _ _ hinv10 h64 h_v7 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_v7 h_v9 hinv10 s10 v7 v9
  store_step with Store.apply_rep s11 v4 v10 _ _ hinv11 h64 h_v4 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v3 dropping h_v10 h_v4 hinv11 s11 v10 v4
  store_step with CtorSpec.eo_and.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_v3 h_v11 dropping hinv12 s12
  store_step with CtorSpec.eo__3c_3d.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_v3 h_v11 h_v12 dropping hinv13 s13
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_v3 h_v11 h_v12 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v14 a0 _ _ hinv15 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v3 h_v11 h_v12 h_v13 dropping h_a0 h_v14 hinv15 s15 v14
  store_step with Store.apply_rep s16 v13 v15 _ _ hinv16 h64 h_v13 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v3 h_v11 h_v12 dropping h_v13 h_v15 hinv16 s16 v13 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 57#u32 (57) (by rfl) hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v3 h_v11 h_v12 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v3 h_v11 h_v12 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v12 v18 _ _ hinv19 h64 h_v12 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v3 h_v11 dropping h_v12 h_v18 hinv19 s19 v12 v18
  store_step with Store.literal_boolean_spec s20 true hinv20 h64 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v3 h_v11 h_v19 dropping hinv20 s20
  store_step with Store.apply_rep s21 v19 v20 _ _ hinv21 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v3 h_v11 dropping h_v19 h_v20 hinv21 s21 v19 v20
  store_step with Store.apply_rep s22 v11 v21 _ _ hinv22 h64 h_v11 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v3 dropping h_v11 h_v21 hinv22 s22 v11 v21
  store_step with Store.apply_rep s23 v3 v22 _ _ hinv23 h64 h_v3 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying dropping h_v22 h_v3 hinv23 s23 v22 v3
  case_done hinv24 hG with h_v23 in EoCases.__eo_prog_str_is_digit_elim.case_0 using hn_a0

/-- logos's `__eo_prog_str_is_digit_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_is_digit_elim x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_is_digit_elim.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_is_digit_elim
  unfold EoCases.__eo_prog_str_is_digit_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_is_digit_elim x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_is_digit_elim.case_0

theorem eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_is_digit_elim x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_concat_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_concat_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo__2b.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_str_2elen.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v10 v12 _ _ hinv13 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_v9 dropping h_v10 h_v12 hinv13 s13 v10 v12
  store_step with CtorSpec.eo__2b.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2elen.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a1 _ _ hinv18 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a1 h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v18 a2 _ _ hinv19 h64 h_v18 h_a2 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a2 h_v18 hinv19 s19 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v20 (by rw [he_v20]; rfl) h_v16 h_v19 hinv20 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 dropping h_v16 h_v19 he_v20 hinv20 e_v20 s20 v16 v19
  store_step with Store.apply_mk_rep s21 v15 v20 _ _ hinv21 h64 h_v15 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v9 h_v13 h_v14 dropping h_v15 h_v20 hinv21 s21 v15 v20
  store_step with Store.apply_mk_rep s22 v14 v21 _ _ hinv22 h64 h_v14 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v9 h_v13 dropping h_v14 h_v21 hinv22 s22 v14 v21
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by rfl) hinv23 h64 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v9 h_v13 h_v22 dropping hinv23 s23
  store_step with Store.apply_mk_rep s24 v22 v23 _ _ hinv24 h64 h_v22 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v9 h_v13 dropping h_v22 h_v23 hinv24 s24 v22 v23
  store_step with Store.apply_mk_rep s25 v13 v24 _ _ hinv25 h64 h_v13 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v9 dropping h_v13 h_v24 hinv25 s25 v13 v24
  store_step with Store.apply_mk_rep s26 v9 v25 _ _ hinv26 h64 h_v9 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying dropping h_v25 h_v9 hinv26 s26 v25 v9
  case_done hinv27 hG with h_v26 in EoCases.__eo_prog_str_len_concat_rec.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_len_concat_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_len_concat_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_concat_rec.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_concat_rec
  unfold EoCases.__eo_prog_str_len_concat_rec.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_concat_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_len_concat_rec.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_len_concat_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_eq_zero_base.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_eq_zero_base.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a1 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_len_eq_zero_base.case_0
  simp only [ite_true]
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_eq_zero_base.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_eq_zero_base.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 a0 _ _ hinv4 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with Store.apply_rep s7 v8 v9 _ _ hinv7 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v8 h_v9 hinv7 s7 v8 v9
  store_step with Store.apply_rep s8 v4 v10 _ _ hinv8 h64 h_v4 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_v2 dropping h_v10 h_v4 hinv8 s8 v10 v4
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 h_v2 h_v11 dropping hinv9 s9
  store_step with Store.apply_rep s10 v12 a0 _ _ hinv10 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v11 dropping h_a0 h_v12 hinv10 s10 v12
  store_step with CtorSpec.eo_Seq.constant s11 hinv11 h64 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v11 h_v13 dropping hinv11 s11
  store_step with Store.apply_rep s12 v14 v2 _ _ hinv12 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v11 h_v13 dropping h_v14 h_v2 hinv12 s12 v14 v2
  store_step with ih.eo__24seq_5fempty s13 v15 _ hinv13 h64 (hG.rem hrem) h_v15 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v11 h_v13 dropping h_v15 hinv13 s13 v15
  store_step with Store.apply_mk_rep s14 v13 v16 _ _ hinv14 h64 h_v13 h_v16 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v11 dropping h_v13 h_v16 hinv14 s14 v13 v16
  store_step with Store.apply_mk_rep s15 v11 v17 _ _ hinv15 h64 h_v11 h_v17 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying dropping h_v11 h_v17 hinv15 s15 v11 v17
  case_done hinv16 hG with h_v18 in EoCases.__eo_prog_str_len_eq_zero_base.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

/-- logos's `__eo_prog_str_len_eq_zero_base` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_len_eq_zero_base x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_eq_zero_base.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_eq_zero_base
  unfold EoCases.__eo_prog_str_len_eq_zero_base.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_eq_zero_base x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_len_eq_zero_base.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_len_eq_zero_base x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0
  simp only [ite_true]
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 h_v6 dropping hinv4 s4
  store_step with Store.apply_rep s5 v7 a0 _ _ hinv5 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 h_v6 dropping h_v7 hinv5 s5 v7
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 h_v6 h_v8 dropping hinv6 s6
  store_step with Store.apply_rep s7 v9 a1 _ _ hinv7 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 h_v6 h_v8 dropping h_v9 hinv7 s7 v9
  store_step with Store.apply_rep s8 v10 a2 _ _ hinv8 h64 h_v10 h_a2 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 h_v6 h_v8 dropping h_v10 hinv8 s8 v10
  store_step with Store.apply_rep s9 v8 v11 _ _ hinv9 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 h_v6 dropping h_v11 h_v8 hinv9 s9 v11 v8
  store_step with Store.apply_rep s10 v6 v12 _ _ hinv10 h64 h_v6 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_v12 h_v6 hinv10 s10 v12 v6
  store_step with Store.apply_rep s11 v5 v13 _ _ hinv11 h64 h_v5 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 dropping h_v13 h_v5 hinv11 s11 v13 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 h_v14 dropping hinv12 s12
  store_step with Store.apply_rep s13 v14 v15 _ _ hinv13 h64 h_v14 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v4 dropping h_v14 h_v15 hinv13 s13 v14 v15
  store_step with Store.apply_rep s14 v4 v16 _ _ hinv14 h64 h_v4 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v16 h_v4 hinv14 s14 v16 v4
  store_step with CtorSpec.eo_and.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v17 h_v18 dropping hinv16 s16
  store_step with Store.apply_rep s17 v19 a0 _ _ hinv17 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_a1 h_a2 h_v2 h_v17 h_v18 dropping h_a0 h_v19 hinv17 s17 v19
  store_step with CtorSpec.eo_Seq.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_a1 h_a2 h_v2 h_v17 h_v18 h_v20 dropping hinv18 s18
  store_step with Store.apply_rep s19 v21 v2 _ _ hinv19 h64 h_v21 h_v2 (by ns_tac) (by ns_tac) as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_a1 h_a2 h_v17 h_v18 h_v20 dropping h_v2 h_v21 hinv19 s19 v2 v21
  store_step with ih.eo__24seq_5fempty s20 v22 _ hinv20 h64 (hG.rem hrem) h_v22 as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_a1 h_a2 h_v17 h_v18 h_v20 dropping h_v22 hinv20 s20 v22
  store_step with Store.apply_mk_rep s21 v20 v23 _ _ hinv21 h64 h_v20 h_v23 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_a1 h_a2 h_v17 h_v18 dropping h_v20 h_v23 hinv21 s21 v20 v23
  store_step with Store.apply_mk_rep s22 v18 v24 _ _ hinv22 h64 h_v18 h_v24 as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_a1 h_a2 h_v17 dropping h_v18 h_v24 hinv22 s22 v18 v24
  store_step with CtorSpec.eo_and.constant s23 hinv23 h64 as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_a1 h_a2 h_v17 h_v25 dropping hinv23 s23
  store_step with CtorSpec.eo__3d.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_a1 h_a2 h_v17 h_v25 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_str_2elen.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_a1 h_a2 h_v17 h_v25 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_a1 h_a2 h_v17 h_v25 h_v26 h_v27 h_v28 dropping hinv26 s26
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s27 hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_a1 h_a2 h_v17 h_v25 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  store_step with Store.apply_rep s28 v30 a1 _ _ hinv28 h64 h_v30 h_a1 (by ns_tac) (by ns_tac) as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_a2 h_v17 h_v25 h_v26 h_v27 h_v28 h_v29 dropping h_a1 h_v30 hinv28 s28 v30
  store_step with Store.apply_rep s29 v31 a2 _ _ hinv29 h64 h_v31 h_a2 (by ns_tac) (by ns_tac) as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v17 h_v25 h_v26 h_v27 h_v28 h_v29 dropping h_a2 h_v31 hinv29 s29 v31
  step as ⟨e_v33, he_v33⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s30 e_v33 (by rw [he_v33]; rfl) h_v29 h_v32 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v17 h_v25 h_v26 h_v27 h_v28 dropping h_v29 h_v32 he_v33 hinv30 e_v33 s30 v29 v32
  store_step with Store.apply_mk_rep s31 v28 v33 _ _ hinv31 h64 h_v28 h_v33 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v17 h_v25 h_v26 h_v27 dropping h_v28 h_v33 hinv31 s31 v28 v33
  store_step with Store.apply_mk_rep s32 v27 v34 _ _ hinv32 h64 h_v27 h_v34 as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v17 h_v25 h_v26 dropping h_v27 h_v34 hinv32 s32 v27 v34
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s33 0#u32 (0) (by rfl) hinv33 h64 as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v17 h_v25 h_v26 h_v35 dropping hinv33 s33
  store_step with Store.apply_mk_rep s34 v35 v36 _ _ hinv34 h64 h_v35 h_v36 as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v17 h_v25 h_v26 dropping h_v35 h_v36 hinv34 s34 v35 v36
  store_step with Store.apply_mk_rep s35 v26 v37 _ _ hinv35 h64 h_v26 h_v37 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v17 h_v25 dropping h_v26 h_v37 hinv35 s35 v26 v37
  store_step with Store.literal_boolean_spec s36 true hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v17 h_v25 h_v38 dropping hinv36 s36
  store_step with Store.apply_mk_rep s37 v38 v39 _ _ hinv37 h64 h_v38 h_v39 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v17 h_v25 dropping h_v38 h_v39 hinv37 s37 v38 v39
  store_step with Store.apply_mk_rep s38 v25 v40 _ _ hinv38 h64 h_v25 h_v40 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v17 dropping h_v25 h_v40 hinv38 s38 v25 v40
  store_step with Store.apply_mk_rep s39 v17 v41 _ _ hinv39 h64 h_v17 h_v41 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying dropping h_v17 h_v41 hinv39 s39 v17 v41
  case_done hinv40 hG with h_v42 in EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2

/-- logos's `__eo_prog_str_len_eq_zero_concat_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_len_eq_zero_concat_rec x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_eq_zero_concat_rec
  unfold EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_eq_zero_concat_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_len_eq_zero_concat_rec.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_len_eq_zero_concat_rec x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_replace_all_inv.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_replace_all_inv.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_len_replace_all_inv.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v14 h_v15 h_v16 hinv3 s3 v14 v15 v16
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2ereplace_5fall.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a2 h_v17 h_v18 dropping h_a1 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a2 _ _ hinv8 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_v17 h_v18 dropping h_a2 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_v17 dropping h_v18 h_v22 hinv9 s9 v18 v22
  store_step with Store.apply_rep s10 v17 v23 _ _ hinv10 h64 h_v17 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a0 dropping h_v17 h_v23 hinv10 s10 v17 v23
  store_step with CtorSpec.eo_str_2elen.constant s11 hinv11 h64 as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a0 h_v24 dropping hinv11 s11
  store_step with Store.apply_rep s12 v25 a0 _ _ hinv12 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_v24 dropping h_a0 h_v25 hinv12 s12 v25
  store_step with Store.apply_rep s13 v24 v26 _ _ hinv13 h64 h_v24 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying dropping h_v24 h_v26 hinv13 s13 v24 v26
  case_done hinv14 hG with h_v27 in EoCases.__eo_prog_str_len_replace_all_inv.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15

/-- logos's `__eo_prog_str_len_replace_all_inv` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_len_replace_all_inv x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_replace_all_inv.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_replace_all_inv
  unfold EoCases.__eo_prog_str_len_replace_all_inv.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_replace_all_inv x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_len_replace_all_inv.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_len_replace_all_inv x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_replace_inv.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_replace_inv.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_len_replace_inv.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v14 h_v15 h_v16 hinv3 s3 v14 v15 v16
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2ereplace.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a2 h_v17 h_v18 dropping h_a1 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a2 _ _ hinv8 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_v17 h_v18 dropping h_a2 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_v17 dropping h_v18 h_v22 hinv9 s9 v18 v22
  store_step with Store.apply_rep s10 v17 v23 _ _ hinv10 h64 h_v17 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a0 dropping h_v17 h_v23 hinv10 s10 v17 v23
  store_step with CtorSpec.eo_str_2elen.constant s11 hinv11 h64 as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a0 h_v24 dropping hinv11 s11
  store_step with Store.apply_rep s12 v25 a0 _ _ hinv12 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_v24 dropping h_a0 h_v25 hinv12 s12 v25
  store_step with Store.apply_rep s13 v24 v26 _ _ hinv13 h64 h_v24 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying dropping h_v24 h_v26 hinv13 s13 v24 v26
  case_done hinv14 hG with h_v27 in EoCases.__eo_prog_str_len_replace_inv.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15

/-- logos's `__eo_prog_str_len_replace_inv` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_len_replace_inv x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_replace_inv.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_replace_inv
  unfold EoCases.__eo_prog_str_len_replace_inv.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_replace_inv x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_len_replace_inv.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_len_replace_inv x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_substr_in_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_substr_in_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 h_v24 h_v25 dropping h_a4 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_same v32 a2 with h_v32 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 h_v42 h_v43 dropping h_a5 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo_str_2elen.constant s10 hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 h_v47 h_v53 h_v54 dropping h_v49 h_v50 h_v51 hinv10 s10 v49 v50 v51
  pat_same v53 v55 with h_v53 h_v55 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_same v54 a0 with h_v54 h_a0 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v47 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__2b.constant s11 hinv11 h64 as ⟨v62, s12, hinv12, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 h_v58 h_v60 h_v61 dropping h_v47 h_v53 h_v54 h_v55 h_v57 hinv11 s11 v47 v53 v54 v55 v57
  pat_same v60 v62 with h_v60 h_v62 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_same v61 a1 with h_v61 h_a1 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v58 as ⟨v64, v65, x_v64, x_v65, h_v64, h_v65, hn_v64, hn_v65⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_unapply h_v64 as ⟨v67, v68, x_v67, x_v68, h_v67, h_v68, hn_v67, hn_v68⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__2b.constant s12 hinv12 h64 as ⟨v69, s13, hinv13, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 h_v65 h_v67 h_v68 dropping h_v58 h_v60 h_v61 h_v62 h_v64 hinv12 s12 v58 v60 v61 v62 v64
  pat_same v67 v69 with h_v67 h_v69 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  pat_same v68 a2 with h_v68 h_a2 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v70, s14, hinv14, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 h_v65 dropping h_v67 h_v68 h_v69 hinv13 s13 v67 v68 v69
  pat_same v65 v70 with h_v65 h_v70 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with Store.literal_boolean_spec s14 true hinv14 h64 as ⟨v71, s15, hinv15, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_v40 dropping h_v65 h_v70 hinv14 s14 v65 v70
  pat_same v40 v71 with h_v40 h_v71 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_len_substr_in_range.case_0
  store_step with CtorSpec.eo__3d.constant s15 hinv15 h64 as ⟨v72, s16, hinv16, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v40 h_v71 hinv15 s15 v40 v71
  store_step with CtorSpec.eo_str_2elen.constant s16 hinv16 h64 as ⟨v73, s17, hinv17, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_v72 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2esubstr.constant s17 hinv17 h64 as ⟨v74, s18, hinv18, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_v72 h_v73 dropping hinv17 s17
  store_step with Store.apply_rep s18 v74 a0 _ _ hinv18 h64 h_v74 h_a0 (by ns_tac) (by ns_tac) as ⟨v75, s19, hinv19, h_v75⟩ growing hG carrying h_a1 h_a2 h_v72 h_v73 dropping h_a0 h_v74 hinv18 s18 v74
  store_step with Store.apply_rep s19 v75 a1 _ _ hinv19 h64 h_v75 h_a1 (by ns_tac) (by ns_tac) as ⟨v76, s20, hinv20, h_v76⟩ growing hG carrying h_a2 h_v72 h_v73 dropping h_a1 h_v75 hinv19 s19 v75
  store_step with Store.apply_rep s20 v76 a2 _ _ hinv20 h64 h_v76 h_a2 (by ns_tac) (by ns_tac) as ⟨v77, s21, hinv21, h_v77⟩ growing hG carrying h_a2 h_v72 h_v73 dropping h_v76 hinv20 s20 v76
  store_step with Store.apply_rep s21 v73 v77 _ _ hinv21 h64 h_v73 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s22, hinv22, h_v78⟩ growing hG carrying h_a2 h_v72 dropping h_v73 h_v77 hinv21 s21 v73 v77
  store_step with Store.apply_rep s22 v72 v78 _ _ hinv22 h64 h_v72 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s23, hinv23, h_v79⟩ growing hG carrying h_a2 dropping h_v72 h_v78 hinv22 s22 v72 v78
  store_step with Store.apply_rep s23 v79 a2 _ _ hinv23 h64 h_v79 h_a2 (by ns_tac) (by ns_tac) as ⟨v80, s24, hinv24, h_v80⟩ growing hG carrying dropping h_a2 h_v79 hinv23 s23 v79
  case_done hinv24 hG with h_v80 in EoCases.__eo_prog_str_len_substr_in_range.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v57 hn_v58 hn_v60 hn_v61 hn_v64 hn_v65 hn_v67 hn_v68

/-- logos's `__eo_prog_str_len_substr_in_range` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_len_substr_in_range x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_substr_in_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_substr_in_range
  unfold EoCases.__eo_prog_str_len_substr_in_range.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_substr_in_range x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_len_substr_in_range.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_len_substr_in_range x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_len_update_inv.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_len_update_inv.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2eupdate.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a2 h_v0 h_v1 dropping h_a1 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a2 _ _ hinv5 h64 h_v4 h_a2 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_a2 h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v1 v5 _ _ hinv6 h64 h_v1 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v5 hinv6 s6 v1 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with CtorSpec.eo_str_2elen.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v7 v9 _ _ hinv10 h64 h_v7 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v7 h_v9 hinv10 s10 v7 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_str_len_update_inv.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_len_update_inv` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_len_update_inv x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_len_update_inv.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_len_update_inv
  unfold EoCases.__eo_prog_str_len_update_inv.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_len_update_inv x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_len_update_inv.case_0

theorem eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_len_update_inv x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_concat_base_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_concat_base_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v23 h_v24 dropping h_a4 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v28 h_v30 h_v31 dropping h_v23 h_v24 h_v25 h_v27 hinv4 s4 v23 v24 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_same v31 a0 with h_v31 h_a0 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  pat_same v28 a2 with h_v28 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v28 h_v30 h_v31 h_v32 hinv5 s5 v28 v30 v31 v32
  pat_same v21 v33 with h_v21 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_leq_concat_base_1.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v21 h_v33 hinv6 s6 v21 v33
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s7 hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 h_v35 dropping hinv8 s8
  store_step with Store.apply_rep s9 v36 a0 _ _ hinv9 h64 h_v36 h_a0 (by ns_tac) (by ns_tac) as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 h_v35 dropping h_v36 hinv9 s9 v36
  store_step with Store.apply_rep s10 v37 a1 _ _ hinv10 h64 h_v37 h_a1 (by ns_tac) (by ns_tac) as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_a2 h_v34 h_v35 dropping h_a1 h_v37 hinv10 s10 v37
  store_step with Store.apply_rep s11 v35 v38 _ _ hinv11 h64 h_v35 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_a2 h_v34 dropping h_v35 h_v38 hinv11 s11 v35 v38
  store_step with Store.apply_rep s12 v39 a2 _ _ hinv12 h64 h_v39 h_a2 (by ns_tac) (by ns_tac) as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_a2 h_v34 dropping h_v39 hinv12 s12 v39
  store_step with Store.apply_rep s13 v34 v40 _ _ hinv13 h64 h_v34 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_a2 dropping h_v34 h_v40 hinv13 s13 v34 v40
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s14 hinv14 h64 as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_a2 h_v41 dropping hinv14 s14
  store_step with Store.apply_rep s15 v42 a0 _ _ hinv15 h64 h_v42 h_a0 (by ns_tac) (by ns_tac) as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a2 h_v41 dropping h_a0 h_v42 hinv15 s15 v42
  store_step with Store.apply_rep s16 v43 a2 _ _ hinv16 h64 h_v43 h_a2 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_v41 dropping h_a2 h_v43 hinv16 s16 v43
  store_step with Store.apply_rep s17 v41 v44 _ _ hinv17 h64 h_v41 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying dropping h_v41 h_v44 hinv17 s17 v41 v44
  case_done hinv18 hG with h_v45 in EoCases.__eo_prog_str_leq_concat_base_1.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28 hn_v30 hn_v31

/-- logos's `__eo_prog_str_leq_concat_base_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_leq_concat_base_1 x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_concat_base_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_concat_base_1
  unfold EoCases.__eo_prog_str_leq_concat_base_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_concat_base_1 x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_leq_concat_base_1.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1 s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_concat_base_1 x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_concat_base_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_concat_base_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_same v15 a1 with h_v15 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v23 h_v24 dropping h_a4 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v28 h_v30 h_v31 dropping h_v23 h_v24 h_v25 h_v27 hinv4 s4 v23 v24 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_same v31 a0 with h_v31 h_a0 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  pat_same v28 a1 with h_v28 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v28 h_v30 h_v31 h_v32 hinv5 s5 v28 v30 v31 v32
  pat_same v21 v33 with h_v21 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_leq_concat_base_2.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v21 h_v33 hinv6 s6 v21 v33
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s7 hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 dropping hinv7 s7
  store_step with Store.apply_rep s8 v35 a0 _ _ hinv8 h64 h_v35 h_a0 (by ns_tac) (by ns_tac) as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 dropping h_v35 hinv8 s8 v35
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 h_v36 dropping hinv9 s9
  store_step with Store.apply_rep s10 v37 a1 _ _ hinv10 h64 h_v37 h_a1 (by ns_tac) (by ns_tac) as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_v34 h_v36 dropping h_v37 hinv10 s10 v37
  store_step with Store.apply_rep s11 v38 a2 _ _ hinv11 h64 h_v38 h_a2 (by ns_tac) (by ns_tac) as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_a1 h_v34 h_v36 dropping h_a2 h_v38 hinv11 s11 v38
  store_step with Store.apply_rep s12 v36 v39 _ _ hinv12 h64 h_v36 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_a1 h_v34 dropping h_v36 h_v39 hinv12 s12 v36 v39
  store_step with Store.apply_rep s13 v34 v40 _ _ hinv13 h64 h_v34 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_a1 dropping h_v34 h_v40 hinv13 s13 v34 v40
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s14 hinv14 h64 as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_a1 h_v41 dropping hinv14 s14
  store_step with Store.apply_rep s15 v42 a0 _ _ hinv15 h64 h_v42 h_a0 (by ns_tac) (by ns_tac) as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a1 h_v41 dropping h_a0 h_v42 hinv15 s15 v42
  store_step with Store.apply_rep s16 v43 a1 _ _ hinv16 h64 h_v43 h_a1 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_v41 dropping h_a1 h_v43 hinv16 s16 v43
  store_step with Store.apply_rep s17 v41 v44 _ _ hinv17 h64 h_v41 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying dropping h_v41 h_v44 hinv17 s17 v41 v44
  case_done hinv18 hG with h_v45 in EoCases.__eo_prog_str_leq_concat_base_2.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28 hn_v30 hn_v31

/-- logos's `__eo_prog_str_leq_concat_base_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_leq_concat_base_2 x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_concat_base_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_concat_base_2
  unfold EoCases.__eo_prog_str_leq_concat_base_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2 s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_concat_base_2 x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_leq_concat_base_2.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2 s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_concat_base_2 x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_concat_false.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_concat_false.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v23 h_v24 dropping h_a6 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 h_v30 h_v31 dropping h_v23 h_v24 h_v25 h_v27 hinv4 s4 v23 v24 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_same v31 a1 with h_v31 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  pat_same v28 a2 with h_v28 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v28 h_v30 h_v31 h_v32 hinv5 s5 v28 v30 v31 v32
  pat_same v21 v33 with h_v21 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_leq_concat_false.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v21 h_v33 hinv6 s6 v21 v33
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s7 hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v34 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v34 h_v35 dropping hinv8 s8
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v34 h_v35 h_v36 dropping hinv9 s9
  store_step with Store.apply_rep s10 v37 a1 _ _ hinv10 h64 h_v37 h_a1 (by ns_tac) (by ns_tac) as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v34 h_v35 h_v36 dropping h_a1 h_v37 hinv10 s10 v37
  store_step with Store.apply_rep s11 v38 a3 _ _ hinv11 h64 h_v38 h_a3 (by ns_tac) (by ns_tac) as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_a2 h_a4 h_v34 h_v35 h_v36 dropping h_a3 h_v38 hinv11 s11 v38
  step as ⟨e_v40, he_v40⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v40 (by rw [he_v40]; rfl) h_v36 h_a0 h_v39 hinv12 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_a2 h_a4 h_v34 h_v35 dropping h_v36 h_v39 he_v40 hinv12 e_v40 s12 v36 v39
  store_step with Store.apply_mk_rep s13 v35 v40 _ _ hinv13 h64 h_v35 h_v40 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_a2 h_a4 h_v34 dropping h_v35 h_v40 hinv13 s13 v35 v40
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_a2 h_a4 h_v34 h_v41 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a0 h_a2 h_a4 h_v34 h_v41 h_v42 dropping hinv15 s15
  store_step with Store.apply_rep s16 v43 a2 _ _ hinv16 h64 h_v43 h_a2 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_a0 h_a4 h_v34 h_v41 h_v42 dropping h_a2 h_v43 hinv16 s16 v43
  store_step with Store.apply_rep s17 v44 a4 _ _ hinv17 h64 h_v44 h_a4 (by ns_tac) (by ns_tac) as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_a0 h_v34 h_v41 h_v42 dropping h_a4 h_v44 hinv17 s17 v44
  step as ⟨e_v46, he_v46⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s18 e_v46 (by rw [he_v46]; rfl) h_v42 h_a0 h_v45 hinv18 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying h_v34 h_v41 dropping h_a0 h_v42 h_v45 he_v46 hinv18 e_v46 s18 v42 v45
  store_step with Store.apply_mk_rep s19 v41 v46 _ _ hinv19 h64 h_v41 h_v46 as ⟨v47, s20, hinv20, h_v47⟩ growing hG carrying h_v34 dropping h_v41 h_v46 hinv19 s19 v41 v46
  store_step with Store.apply_mk_rep s20 v34 v47 _ _ hinv20 h64 h_v34 h_v47 as ⟨v48, s21, hinv21, h_v48⟩ growing hG carrying dropping h_v34 h_v47 hinv20 s20 v34 v47
  store_step with Store.literal_boolean_spec s21 false hinv21 h64 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v48 dropping hinv21 s21
  store_step with Store.apply_mk_rep s22 v48 v49 _ _ hinv22 h64 h_v48 h_v49 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying dropping h_v48 h_v49 hinv22 s22 v48 v49
  case_done hinv23 hG with h_v50 in EoCases.__eo_prog_str_leq_concat_false.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28 hn_v30 hn_v31

/-- logos's `__eo_prog_str_leq_concat_false` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_leq_concat_false x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_concat_false.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_concat_false
  unfold EoCases.__eo_prog_str_leq_concat_false.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_concat_false x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_leq_concat_false.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_concat_false x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_concat_true.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_concat_true.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v21 h_v23 h_v24 dropping h_a6 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v21 h_v28 h_v30 h_v31 dropping h_v23 h_v24 h_v25 h_v27 hinv4 s4 v23 v24 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_same v31 a1 with h_v31 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_same v28 a2 with h_v28 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v21 dropping h_v28 h_v30 h_v31 h_v32 hinv5 s5 v28 v30 v31 v32
  pat_same v21 v33 with h_v21 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v35, x_v35, h_v35⟩ else hinv6 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v35 as ⟨v37, v38, x_v37, x_v38, h_v37, h_v38, hn_v37, hn_v38⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v37 as ⟨v40, v41, x_v40, x_v41, h_v40, h_v41, hn_v40, hn_v41⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v42, s7, hinv7, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v38 h_v40 h_v41 dropping h_a7 h_v21 h_v33 h_v35 h_v37 hinv6 s6 v21 v33 v35 v37
  pat_same v40 v42 with h_v40 h_v42 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_unapply h_v44 as ⟨v47, v48, x_v47, x_v48, h_v47, h_v48, hn_v47, hn_v48⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s7 hinv7 h64 as ⟨v49, s8, hinv8, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v38 h_v45 h_v47 h_v48 dropping h_v40 h_v41 h_v42 h_v44 hinv7 s7 v40 v41 v42 v44
  pat_same v47 v49 with h_v47 h_v49 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_same v48 a1 with h_v48 h_a1 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  pat_same v45 a2 with h_v45 h_a2 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v50, s9, hinv9, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v38 dropping h_v45 h_v47 h_v48 h_v49 hinv8 s8 v45 v47 v48 v49
  pat_same v38 v50 with h_v38 h_v50 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_leq_concat_true.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v38 h_v50 hinv9 s9 v38 v50
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s10 hinv10 h64 as ⟨v52, s11, hinv11, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v51 dropping hinv10 s10
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v53, s12, hinv12, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v51 h_v52 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v54, s13, hinv13, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v51 h_v52 h_v53 dropping hinv12 s12
  store_step with Store.apply_rep s13 v54 a1 _ _ hinv13 h64 h_v54 h_a1 (by ns_tac) (by ns_tac) as ⟨v55, s14, hinv14, h_v55⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v51 h_v52 h_v53 dropping h_a1 h_v54 hinv13 s13 v54
  store_step with Store.apply_rep s14 v55 a3 _ _ hinv14 h64 h_v55 h_a3 (by ns_tac) (by ns_tac) as ⟨v56, s15, hinv15, h_v56⟩ growing hG carrying h_a0 h_a2 h_a4 h_v51 h_v52 h_v53 dropping h_a3 h_v55 hinv14 s14 v55
  step as ⟨e_v57, he_v57⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s15 e_v57 (by rw [he_v57]; rfl) h_v53 h_a0 h_v56 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v57, s16, hinv16, h_v57⟩ growing hG carrying h_a0 h_a2 h_a4 h_v51 h_v52 dropping h_v53 h_v56 he_v57 hinv15 e_v57 s15 v53 v56
  store_step with Store.apply_mk_rep s16 v52 v57 _ _ hinv16 h64 h_v52 h_v57 as ⟨v58, s17, hinv17, h_v58⟩ growing hG carrying h_a0 h_a2 h_a4 h_v51 dropping h_v52 h_v57 hinv16 s16 v52 v57
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v59, s18, hinv18, h_v59⟩ growing hG carrying h_a0 h_a2 h_a4 h_v51 h_v58 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v60, s19, hinv19, h_v60⟩ growing hG carrying h_a0 h_a2 h_a4 h_v51 h_v58 h_v59 dropping hinv18 s18
  store_step with Store.apply_rep s19 v60 a2 _ _ hinv19 h64 h_v60 h_a2 (by ns_tac) (by ns_tac) as ⟨v61, s20, hinv20, h_v61⟩ growing hG carrying h_a0 h_a4 h_v51 h_v58 h_v59 dropping h_a2 h_v60 hinv19 s19 v60
  store_step with Store.apply_rep s20 v61 a4 _ _ hinv20 h64 h_v61 h_a4 (by ns_tac) (by ns_tac) as ⟨v62, s21, hinv21, h_v62⟩ growing hG carrying h_a0 h_v51 h_v58 h_v59 dropping h_a4 h_v61 hinv20 s20 v61
  step as ⟨e_v63, he_v63⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s21 e_v63 (by rw [he_v63]; rfl) h_v59 h_a0 h_v62 hinv21 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v63, s22, hinv22, h_v63⟩ growing hG carrying h_v51 h_v58 dropping h_a0 h_v59 h_v62 he_v63 hinv21 e_v63 s21 v59 v62
  store_step with Store.apply_mk_rep s22 v58 v63 _ _ hinv22 h64 h_v58 h_v63 as ⟨v64, s23, hinv23, h_v64⟩ growing hG carrying h_v51 dropping h_v58 h_v63 hinv22 s22 v58 v63
  store_step with Store.apply_mk_rep s23 v51 v64 _ _ hinv23 h64 h_v51 h_v64 as ⟨v65, s24, hinv24, h_v65⟩ growing hG carrying dropping h_v51 h_v64 hinv23 s23 v51 v64
  store_step with Store.literal_boolean_spec s24 true hinv24 h64 as ⟨v66, s25, hinv25, h_v66⟩ growing hG carrying h_v65 dropping hinv24 s24
  store_step with Store.apply_mk_rep s25 v65 v66 _ _ hinv25 h64 h_v65 h_v66 as ⟨v67, s26, hinv26, h_v67⟩ growing hG carrying dropping h_v65 h_v66 hinv25 s25 v65 v66
  case_done hinv26 hG with h_v67 in EoCases.__eo_prog_str_leq_concat_true.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28 hn_v30 hn_v31 hn_v37 hn_v38 hn_v40 hn_v41 hn_v44 hn_v45 hn_v47 hn_v48

/-- logos's `__eo_prog_str_leq_concat_true` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_leq_concat_true x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_concat_true.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_concat_true
  unfold EoCases.__eo_prog_str_leq_concat_true.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_concat_true x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_leq_concat_true.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_concat_true x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_empty.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_empty.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v2 hinv3 s3 v1 v2
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_a0 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv7 s7 v5 v6
  case_done hinv8 hG with h_v7 in EoCases.__eo_prog_str_leq_empty.case_0 using hn_a0

/-- logos's `__eo_prog_str_leq_empty` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2dempty.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_leq_empty x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_empty.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_empty
  unfold EoCases.__eo_prog_str_leq_empty.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2dempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dleq_2dempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_empty x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2dempty.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2dempty
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_leq_empty.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2dempty_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2dempty.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dleq_2dempty
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2dempty s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_empty x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2dempty_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_empty_eq.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_empty_eq.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v5 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v5 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with Store.apply_rep s10 v5 v9 _ _ hinv10 h64 h_v5 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v5 h_v9 hinv10 s10 v5 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_str_leq_empty_eq.case_0 using hn_a0

/-- logos's `__eo_prog_str_leq_empty_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_leq_empty_eq x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_empty_eq.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_empty_eq
  unfold EoCases.__eo_prog_str_leq_empty_eq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_empty_eq x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_leq_empty_eq.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_empty_eq x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dleq_2did_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dleq_2did s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_leq_id.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_leq_id.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dleq_2did
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v4 h_v5 hinv6 s6 v4 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_str_leq_id.case_0 using hn_a0

/-- logos's `__eo_prog_str_leq_id` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dleq_2did.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_leq_id x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_leq_id.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_leq_id
  unfold EoCases.__eo_prog_str_leq_id.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dleq_2did_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dleq_2did s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_leq_id x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dleq_2did.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dleq_2did
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dleq_2did_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_leq_id.case_0

theorem eo__24eo_5fprog_5fstr_2dleq_2did_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dleq_2did.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dleq_2did
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dleq_2did s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_leq_id x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dleq_2did_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dlt_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dlt_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_lt_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_lt_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dlt_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2e_3c.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_and.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_not.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 h_v6 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 h_v6 dropping h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v6 v9 _ _ hinv10 h64 h_v6 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping h_v6 h_v9 hinv10 s10 v6 v9
  store_step with Store.apply_rep s11 v5 v10 _ _ hinv11 h64 h_v5 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v10 h_v5 hinv11 s11 v10 v5
  store_step with CtorSpec.eo_and.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v13 a0 _ _ hinv14 h64 h_v13 h_a0 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_v4 h_v11 h_v12 dropping h_a0 h_v13 hinv14 s14 v13
  store_step with Store.apply_rep s15 v14 a1 _ _ hinv15 h64 h_v14 h_a1 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 h_v11 h_v12 dropping h_a1 h_v14 hinv15 s15 v14
  store_step with Store.apply_rep s16 v12 v15 _ _ hinv16 h64 h_v12 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v4 h_v11 dropping h_v12 h_v15 hinv16 s16 v12 v15
  store_step with Store.literal_boolean_spec s17 true hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v4 h_v11 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v16 v17 _ _ hinv18 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v4 h_v11 dropping h_v16 h_v17 hinv18 s18 v16 v17
  store_step with Store.apply_rep s19 v11 v18 _ _ hinv19 h64 h_v11 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v4 dropping h_v11 h_v18 hinv19 s19 v11 v18
  store_step with Store.apply_rep s20 v4 v19 _ _ hinv20 h64 h_v4 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying dropping h_v19 h_v4 hinv20 s20 v19 v4
  case_done hinv21 hG with h_v20 in EoCases.__eo_prog_str_lt_elim.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_lt_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dlt_2delim.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_lt_elim x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_lt_elim.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_lt_elim
  unfold EoCases.__eo_prog_str_lt_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dlt_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dlt_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_lt_elim x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dlt_2delim.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dlt_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dlt_2delim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_lt_elim.case_0

theorem eo__24eo_5fprog_5fstr_2dlt_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dlt_2delim.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dlt_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dlt_2delim s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_lt_elim x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dlt_2delim_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2550000 in
theorem case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v16 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v22 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_v2 h_v9 h_v19 h_v23 h_v25 h_v26 dropping h_v16 h_v18 h_v20 h_v22 hinv3 s3 v16 v18 v20 v22
  pat_same v25 v27 with h_v25 h_v27 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v23 as ⟨v29, v30, x_v29, x_v30, h_v29, h_v30, hn_v29, hn_v30⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v29 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_v2 h_v9 h_v19 h_v26 h_v30 h_v32 h_v33 dropping h_v23 h_v25 h_v27 h_v29 hinv4 s4 v23 v25 v27 v29
  pat_same v32 v34 with h_v32 h_v34 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v9 as ⟨v36, v37, x_v36, x_v37, h_v36, h_v37, hn_v36, hn_v37⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v36 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v41, s6, hinv6, h_v41⟩ growing hG carrying h_v2 h_v19 h_v26 h_v30 h_v33 h_v37 h_v39 h_v40 dropping h_v32 h_v34 h_v36 h_v9 hinv5 s5 v32 v34 v36 v9
  pat_same v39 v41 with h_v39 h_v41 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v37 as ⟨v43, v44, x_v43, x_v44, h_v43, h_v44, hn_v43, hn_v44⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v48, s7, hinv7, h_v48⟩ growing hG carrying h_v2 h_v19 h_v26 h_v30 h_v33 h_v40 h_v44 h_v46 h_v47 dropping h_v37 h_v39 h_v41 h_v43 hinv6 s6 v37 v39 v41 v43
  pat_same v46 v48 with h_v46 h_v48 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v44 as ⟨v50, v51, x_v50, x_v51, h_v50, h_v51, hn_v50, hn_v51⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v55, s8, hinv8, h_v55⟩ growing hG carrying h_v2 h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v51 h_v53 h_v54 dropping h_v44 h_v46 h_v48 h_v50 hinv7 s7 v44 v46 v48 v50
  pat_same v53 v55 with h_v53 h_v55 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_same v51 v30 with h_v51 h_v30 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v2 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s8 hinv8 h64 as ⟨v62, s9, hinv9, h_v62⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v58 h_v60 h_v61 dropping h_v2 h_v51 h_v53 h_v55 h_v57 hinv8 s8 v2 v51 v53 v55 v57
  pat_same v60 v62 with h_v60 h_v62 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_same v61 v26 with h_v61 h_v26 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v58 as ⟨v64, v65, x_v64, x_v65, h_v64, h_v65, hn_v64, hn_v65⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v64 as ⟨v67, v68, x_v67, x_v68, h_v67, h_v68, hn_v67, hn_v68⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v69, s10, hinv10, h_v69⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v65 h_v67 h_v68 dropping h_v58 h_v60 h_v61 h_v62 h_v64 hinv9 s9 v58 v60 v61 v62 v64
  pat_same v67 v69 with h_v67 h_v69 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_same v68 v40 with h_v68 h_v40 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v65 as ⟨v71, v72, x_v71, x_v72, h_v71, h_v72, hn_v71, hn_v72⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v71 as ⟨v74, v75, x_v74, x_v75, h_v74, h_v75, hn_v74, hn_v75⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v76, s11, hinv11, h_v76⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v72 h_v74 h_v75 dropping h_v65 h_v67 h_v68 h_v69 h_v71 hinv10 s10 v65 v67 v68 v69 v71
  pat_same v74 v76 with h_v74 h_v76 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_same v75 v47 with h_v75 h_v47 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v72 as ⟨v78, v79, x_v78, x_v79, h_v78, h_v79, hn_v78, hn_v79⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_unapply h_v78 as ⟨v81, v82, x_v81, x_v82, h_v81, h_v82, hn_v81, hn_v82⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v83, s12, hinv12, h_v83⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v79 h_v81 h_v82 dropping h_v72 h_v74 h_v75 h_v76 h_v78 hinv11 s11 v72 v74 v75 v76 v78
  pat_same v81 v83 with h_v81 h_v83 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_same v82 v54 with h_v82 h_v54 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  pat_same v79 v30 with h_v79 h_v30 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  store_step with ih.eo__24str_5fis_5fempty s12 v30 _ hinv12 h64 (hG.rem hrem) h_v30 as ⟨v84, s13, hinv13, h_v84⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v79 h_v81 h_v82 h_v83 hinv12 s12 v79 v81 v82 v83
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v85, s14, hinv14, h_v85⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v84 dropping hinv13 s13
  have h_req_v156 := (show requires_7_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s14 v84 v85 v40 v54 v19 v33 v26 v30 v47 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_7_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s14
    req_same v84 v85 with h_v84 h_v85 using hinv14 hG
    req_stuck h_v84 as hq_v84 using hinv14 hG
    store_step with ih.eo__24str_5fvalue_5flen s14 v40 _ hinv14 h64 (hG.rem hrem) h_v40 as ⟨v86, s15, hinv15, h_v86⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v84 h_v85 hinv14 s14 v84 v85
    step as ⟨e_v87, he_v87⟩
    store_step with Store.builtin_spec_is_z s15 e_v87 (by rw [he_v87]; rfl) h_v86 hinv15 h64 as ⟨v87, s16, hinv16, h_v87⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v86 he_v87 hinv15 e_v87 s15 v86
    store_step with Store.literal_boolean_spec s16 true hinv16 h64 as ⟨v88, s17, hinv17, h_v88⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v87 dropping hinv16 s16
    have h_req_v155 := (show requires_6_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s17 v87 v88 v54 v19 v40 v33 v26 v30 v47 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_6_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s17
      req_same v87 v88 with h_v87 h_v88 using hinv17 hG
      req_stuck h_v87 as hq_v87 using hinv17 hG
      store_step with ih.eo__24str_5fvalue_5flen s17 v54 _ hinv17 h64 (hG.rem hrem) h_v54 as ⟨v89, s18, hinv18, h_v89⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v87 h_v88 hinv17 s17 v87 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s18 e_v90 (by rw [he_v90]; rfl) h_v89 hinv18 h64 as ⟨v90, s19, hinv19, h_v90⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v89 he_v90 hinv18 e_v90 s18 v89
      store_step with Store.literal_boolean_spec s19 true hinv19 h64 as ⟨v91, s20, hinv20, h_v91⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v90 dropping hinv19 s19
      have h_req_v154 := (show requires_5_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s20 v90 v91 v19 v40 v33 v54 v26 v30 v47 ⦃ r s' => s'.Inv ∧ s20.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_5_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s20
        req_same v90 v91 with h_v90 h_v91 using hinv20 hG
        req_stuck h_v90 as hq_v90 using hinv20 hG
        store_step with ih.eo__24str_5fvalue_5flen s20 v19 _ hinv20 h64 (hG.rem hrem) h_v19 as ⟨v92, s21, hinv21, h_v92⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v90 h_v91 hinv20 s20 v90 v91
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v93, s22, hinv22, h_v93⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 dropping hinv21 s21
        step as ⟨e_v94, he_v94⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v94 (by rw [he_v94]; rfl) h_v93 h_v19 hinv22 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v94, s23, hinv23, h_v94⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 dropping h_v93 he_v94 hinv22 e_v94 s22 v93
        store_step with ih.eo__24str_5fflatten s23 v94 _ hinv23 h64 (hG.rem hrem) h_v94 as ⟨v95, s24, hinv24, h_v95⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 dropping h_v94 hinv23 s23 v94
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v96, s25, hinv25, h_v96⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 h_v95 dropping hinv24 s24
        step as ⟨e_v97, he_v97⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v97 (by rw [he_v97]; rfl) h_v96 h_v40 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v97, s26, hinv26, h_v97⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 h_v95 dropping h_v96 he_v97 hinv25 e_v97 s25 v96
        store_step with ih.eo__24str_5fflatten s26 v97 _ hinv26 h64 (hG.rem hrem) h_v97 as ⟨v98, s27, hinv27, h_v98⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 h_v95 dropping h_v97 hinv26 s26 v97
        store_step with ih.eo__24str_5foverlap_5frec s27 v95 v98 _ _ hinv27 h64 (hG.rem hrem) h_v95 h_v98 as ⟨v99, s28, hinv28, h_v99⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v92 dropping h_v95 h_v98 hinv27 s27 v95 v98
        step as ⟨e_v100, he_v100⟩
        store_step with Store.builtin_spec_gt s28 e_v100 (by rw [he_v100]; rfl) h_v92 h_v99 hinv28 h64 as ⟨v100, s29, hinv29, h_v100⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v92 h_v99 he_v100 hinv28 e_v100 s28 v92 v99
        store_step with Store.literal_boolean_spec s29 false hinv29 h64 as ⟨v101, s30, hinv30, h_v101⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v100 dropping hinv29 s29
        have h_req_v153 := (show requires_4_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s30 v100 v101 v33 v54 v19 v26 v30 v40 v47 ⦃ r s' => s'.Inv ∧ s30.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold requires_4_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s30
          req_same v100 v101 with h_v100 h_v101 using hinv30 hG
          req_stuck h_v100 as hq_v100 using hinv30 hG
          store_step with ih.eo__24str_5fvalue_5flen s30 v33 _ hinv30 h64 (hG.rem hrem) h_v33 as ⟨v102, s31, hinv31, h_v102⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v100 h_v101 hinv30 s30 v100 v101
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s31 hinv31 h64 as ⟨v103, s32, hinv32, h_v103⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 dropping hinv31 s31
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v104, s33, hinv33, h_v104⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v103 dropping hinv32 s32
          step as ⟨e_v105, he_v105⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s33 e_v105 (by rw [he_v105]; rfl) h_v104 h_v33 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v105, s34, hinv34, h_v105⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v103 dropping h_v104 he_v105 hinv33 e_v105 s33 v104
          store_step with ih.eo__24str_5fflatten s34 v105 _ hinv34 h64 (hG.rem hrem) h_v105 as ⟨v106, s35, hinv35, h_v106⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v103 dropping h_v105 hinv34 s34 v105
          step as ⟨e_v107, he_v107⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s35 e_v107 (by rw [he_v107]; rfl) h_v103 h_v106 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v107, s36, hinv36, h_v107⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 dropping h_v103 h_v106 he_v107 hinv35 e_v107 s35 v103 v106
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s36 hinv36 h64 as ⟨v108, s37, hinv37, h_v108⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v107 dropping hinv36 s36
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v109, s38, hinv38, h_v109⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v107 h_v108 dropping hinv37 s37
          step as ⟨e_v110, he_v110⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s38 e_v110 (by rw [he_v110]; rfl) h_v109 h_v54 hinv38 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v110, s39, hinv39, h_v110⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v107 h_v108 dropping h_v109 he_v110 hinv38 e_v110 s38 v109
          store_step with ih.eo__24str_5fflatten s39 v110 _ hinv39 h64 (hG.rem hrem) h_v110 as ⟨v111, s40, hinv40, h_v111⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v107 h_v108 dropping h_v110 hinv39 s39 v110
          step as ⟨e_v112, he_v112⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s40 e_v112 (by rw [he_v112]; rfl) h_v108 h_v111 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v112, s41, hinv41, h_v112⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 h_v107 dropping h_v108 h_v111 he_v112 hinv40 e_v112 s40 v108 v111
          store_step with ih.eo__24str_5foverlap_5frec s41 v107 v112 _ _ hinv41 h64 (hG.rem hrem) h_v107 h_v112 as ⟨v113, s42, hinv42, h_v113⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v102 dropping h_v107 h_v112 hinv41 s41 v107 v112
          step as ⟨e_v114, he_v114⟩
          store_step with Store.builtin_spec_gt s42 e_v114 (by rw [he_v114]; rfl) h_v102 h_v113 hinv42 h64 as ⟨v114, s43, hinv43, h_v114⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v102 h_v113 he_v114 hinv42 e_v114 s42 v102 v113
          store_step with Store.literal_boolean_spec s43 false hinv43 h64 as ⟨v115, s44, hinv44, h_v115⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v114 dropping hinv43 s43
          have h_req_v152 := (show requires_2_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s44 v114 v115 v19 v26 v33 v30 v40 v47 v54 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold requires_2_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s44
            req_same v114 v115 with h_v114 h_v115 using hinv44 hG
            req_stuck h_v114 as hq_v114 using hinv44 hG
            store_step with CtorSpec.eo__3d.constant s44 hinv44 h64 as ⟨v116, s45, hinv45, h_v116⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 dropping h_v114 h_v115 hinv44 s44 v114 v115
            store_step with CtorSpec.eo_str_2econtains.constant s45 hinv45 h64 as ⟨v117, s46, hinv46, h_v117⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v116 dropping hinv45 s45
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v118, s47, hinv47, h_v118⟩ growing hG carrying h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v116 h_v117 dropping hinv46 s46
            store_step with Store.apply_rep s47 v118 v19 _ _ hinv47 h64 h_v118 h_v19 (by ns_tac) (by ns_tac) as ⟨v119, s48, hinv48, h_v119⟩ growing hG carrying h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v116 h_v117 dropping h_v118 h_v19 hinv47 s47 v118 v19
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v120, s49, hinv49, h_v120⟩ growing hG carrying h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v116 h_v117 h_v119 dropping hinv48 s48
            store_step with Store.apply_rep s49 v120 v26 _ _ hinv49 h64 h_v120 h_v26 (by ns_tac) (by ns_tac) as ⟨v121, s50, hinv50, h_v121⟩ growing hG carrying h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v116 h_v117 h_v119 dropping h_v120 hinv49 s49 v120
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v122, s51, hinv51, h_v122⟩ growing hG carrying h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v116 h_v117 h_v119 h_v121 dropping hinv50 s50
            store_step with Store.apply_rep s51 v122 v33 _ _ hinv51 h64 h_v122 h_v33 (by ns_tac) (by ns_tac) as ⟨v123, s52, hinv52, h_v123⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v117 h_v119 h_v121 dropping h_v122 h_v33 hinv51 s51 v122 v33
            store_step with Store.apply_rep s52 v123 v30 _ _ hinv52 h64 h_v123 h_v30 (by ns_tac) (by ns_tac) as ⟨v124, s53, hinv53, h_v124⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v117 h_v119 h_v121 dropping h_v123 hinv52 s52 v123
            store_step with Store.apply_rep s53 v121 v124 _ _ hinv53 h64 h_v121 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s54, hinv54, h_v125⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v117 h_v119 dropping h_v121 h_v124 hinv53 s53 v121 v124
            store_step with Store.apply_rep s54 v119 v125 _ _ hinv54 h64 h_v119 h_v125 (by ns_tac) (by ns_tac) as ⟨v126, s55, hinv55, h_v126⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v117 dropping h_v119 h_v125 hinv54 s54 v119 v125
            store_step with Store.apply_rep s55 v117 v126 _ _ hinv55 h64 h_v117 h_v126 (by ns_tac) (by ns_tac) as ⟨v127, s56, hinv56, h_v127⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 dropping h_v117 h_v126 hinv55 s55 v117 v126
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v128, s57, hinv57, h_v128⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 dropping hinv56 s56
            store_step with Store.apply_rep s57 v128 v40 _ _ hinv57 h64 h_v128 h_v40 (by ns_tac) (by ns_tac) as ⟨v129, s58, hinv58, h_v129⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 dropping h_v128 hinv57 s57 v128
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s58 hinv58 h64 as ⟨v130, s59, hinv59, h_v130⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 h_v129 dropping hinv58 s58
            store_step with Store.apply_rep s59 v130 v47 _ _ hinv59 h64 h_v130 h_v47 (by ns_tac) (by ns_tac) as ⟨v131, s60, hinv60, h_v131⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 h_v129 dropping h_v130 hinv59 s59 v130
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s60 hinv60 h64 as ⟨v132, s61, hinv61, h_v132⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 h_v129 h_v131 dropping hinv60 s60
            store_step with Store.apply_rep s61 v132 v54 _ _ hinv61 h64 h_v132 h_v54 (by ns_tac) (by ns_tac) as ⟨v133, s62, hinv62, h_v133⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 h_v129 h_v131 dropping h_v132 hinv61 s61 v132
            store_step with Store.apply_rep s62 v133 v30 _ _ hinv62 h64 h_v133 h_v30 (by ns_tac) (by ns_tac) as ⟨v134, s63, hinv63, h_v134⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 h_v129 h_v131 dropping h_v133 hinv62 s62 v133
            store_step with Store.apply_rep s63 v131 v134 _ _ hinv63 h64 h_v131 h_v134 (by ns_tac) (by ns_tac) as ⟨v135, s64, hinv64, h_v135⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 h_v129 dropping h_v131 h_v134 hinv63 s63 v131 v134
            store_step with Store.apply_rep s64 v129 v135 _ _ hinv64 h64 h_v129 h_v135 (by ns_tac) (by ns_tac) as ⟨v136, s65, hinv65, h_v136⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 h_v127 dropping h_v129 h_v135 hinv64 s64 v129 v135
            store_step with Store.apply_rep s65 v127 v136 _ _ hinv65 h64 h_v127 h_v136 (by ns_tac) (by ns_tac) as ⟨v137, s66, hinv66, h_v137⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v116 dropping h_v127 h_v136 hinv65 s65 v127 v136
            store_step with Store.apply_rep s66 v116 v137 _ _ hinv66 h64 h_v116 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s67, hinv67, h_v138⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 dropping h_v116 h_v137 hinv66 s66 v116 v137
            store_step with CtorSpec.eo_str_2econtains.constant s67 hinv67 h64 as ⟨v139, s68, hinv68, h_v139⟩ growing hG carrying h_v26 h_v30 h_v40 h_v47 h_v54 h_v138 dropping hinv67 s67
            store_step with Store.apply_rep s68 v139 v26 _ _ hinv68 h64 h_v139 h_v26 (by ns_tac) (by ns_tac) as ⟨v140, s69, hinv69, h_v140⟩ growing hG carrying h_v30 h_v40 h_v47 h_v54 h_v138 dropping h_v139 h_v26 hinv68 s68 v139 v26
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v141, s70, hinv70, h_v141⟩ growing hG carrying h_v30 h_v40 h_v47 h_v54 h_v138 h_v140 dropping hinv69 s69
            store_step with Store.apply_rep s70 v141 v40 _ _ hinv70 h64 h_v141 h_v40 (by ns_tac) (by ns_tac) as ⟨v142, s71, hinv71, h_v142⟩ growing hG carrying h_v30 h_v47 h_v54 h_v138 h_v140 dropping h_v141 h_v40 hinv70 s70 v141 v40
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v143, s72, hinv72, h_v143⟩ growing hG carrying h_v30 h_v47 h_v54 h_v138 h_v140 h_v142 dropping hinv71 s71
            store_step with Store.apply_rep s72 v143 v47 _ _ hinv72 h64 h_v143 h_v47 (by ns_tac) (by ns_tac) as ⟨v144, s73, hinv73, h_v144⟩ growing hG carrying h_v30 h_v54 h_v138 h_v140 h_v142 dropping h_v143 h_v47 hinv72 s72 v143 v47
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v145, s74, hinv74, h_v145⟩ growing hG carrying h_v30 h_v54 h_v138 h_v140 h_v142 h_v144 dropping hinv73 s73
            store_step with Store.apply_rep s74 v145 v54 _ _ hinv74 h64 h_v145 h_v54 (by ns_tac) (by ns_tac) as ⟨v146, s75, hinv75, h_v146⟩ growing hG carrying h_v30 h_v138 h_v140 h_v142 h_v144 dropping h_v145 h_v54 hinv74 s74 v145 v54
            store_step with Store.apply_rep s75 v146 v30 _ _ hinv75 h64 h_v146 h_v30 (by ns_tac) (by ns_tac) as ⟨v147, s76, hinv76, h_v147⟩ growing hG carrying h_v138 h_v140 h_v142 h_v144 dropping h_v146 h_v30 hinv75 s75 v146 v30
            store_step with Store.apply_rep s76 v144 v147 _ _ hinv76 h64 h_v144 h_v147 (by ns_tac) (by ns_tac) as ⟨v148, s77, hinv77, h_v148⟩ growing hG carrying h_v138 h_v140 h_v142 dropping h_v144 h_v147 hinv76 s76 v144 v147
            store_step with Store.apply_rep s77 v142 v148 _ _ hinv77 h64 h_v142 h_v148 (by ns_tac) (by ns_tac) as ⟨v149, s78, hinv78, h_v149⟩ growing hG carrying h_v138 h_v140 dropping h_v142 h_v148 hinv77 s77 v142 v148
            store_step with Store.apply_rep s78 v140 v149 _ _ hinv78 h64 h_v140 h_v149 (by ns_tac) (by ns_tac) as ⟨v150, s79, hinv79, h_v150⟩ growing hG carrying h_v138 dropping h_v140 h_v149 hinv78 s78 v140 v149
            store_step with Store.apply_rep s79 v138 v150 _ _ hinv79 h64 h_v138 h_v150 (by ns_tac) (by ns_tac) as ⟨v151, s80, hinv80, h_v151⟩ growing hG carrying dropping h_v138 h_v150 hinv79 s79 v138 v150
            req_done hinv80 hG with h_v151 using hq_v114)
          store_step with h_req_v152 as ⟨v152, s81, hinv81, h_v152⟩ growing hG carrying dropping h_req_v152 h_v114 h_v115 h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 hinv44 s44 v114 v115 v19 v26 v30 v33 v40 v47 v54
          req_done hinv81 hG with h_v152 using hq_v100)
        store_step with h_req_v153 as ⟨v153, s82, hinv82, h_v153⟩ growing hG carrying dropping h_req_v153 h_v100 h_v101 h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 hinv30 s30 v100 v101 v19 v26 v30 v33 v40 v47 v54
        req_done hinv82 hG with h_v153 using hq_v90)
      store_step with h_req_v154 as ⟨v154, s83, hinv83, h_v154⟩ growing hG carrying dropping h_req_v154 h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v90 h_v91 hinv20 s20 v19 v26 v30 v33 v40 v47 v54 v90 v91
      req_done hinv83 hG with h_v154 using hq_v87)
    store_step with h_req_v155 as ⟨v155, s84, hinv84, h_v155⟩ growing hG carrying dropping h_req_v155 h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v87 h_v88 hinv17 s17 v19 v26 v30 v33 v40 v47 v54 v87 v88
    req_done hinv84 hG with h_v155 using hq_v84)
  store_step with h_req_v156 as ⟨v156, s85, hinv85, h_v156⟩ growing hG carrying dropping h_req_v156 h_v19 h_v26 h_v30 h_v33 h_v40 h_v47 h_v54 h_v84 h_v85 hinv14 s14 v19 v26 v30 v33 v40 v47 v54 v84 v85
  case_done hinv85 hG with h_v156 in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23 hn_v25 hn_v26 hn_v29 hn_v30 hn_v32 hn_v33 hn_v36 hn_v37 hn_v39 hn_v40 hn_v43 hn_v44 hn_v46 hn_v47 hn_v50 hn_v51 hn_v53 hn_v54 hn_v57 hn_v58 hn_v60 hn_v61 hn_v64 hn_v65 hn_v67 hn_v68 hn_v71 hn_v72 hn_v74 hn_v75 hn_v78 hn_v79 hn_v81 hn_v82

/-- logos's `__eo_prog_str_overlap_endpoints_ctn` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_overlap_endpoints_ctn x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_overlap_endpoints_ctn
  unfold EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_overlap_endpoints_ctn x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_overlap_endpoints_ctn.case_0

theorem eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_overlap_endpoints_ctn x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2eindexof.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 h_v15 dropping h_v11 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v11 v4 v5 v6 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v18 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v21 h_v22 dropping h_v14 h_v15 h_v16 h_v18 hinv2 s2 v14 v15 v16 v18
  pat_same v21 v23 with h_v21 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v19 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying h_v2 h_v9 h_v12 h_v22 h_v26 h_v28 h_v29 dropping h_v19 h_v21 h_v23 h_v25 hinv3 s3 v19 v21 v23 v25
  pat_same v28 v30 with h_v28 h_v30 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v12 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v37, s5, hinv5, h_v37⟩ growing hG carrying h_v2 h_v9 h_v22 h_v26 h_v29 h_v33 h_v35 h_v36 dropping h_v12 h_v28 h_v30 h_v32 hinv4 s4 v12 v28 v30 v32
  pat_same v35 v37 with h_v35 h_v37 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v33 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v44, s6, hinv6, h_v44⟩ growing hG carrying h_v2 h_v9 h_v22 h_v26 h_v29 h_v36 h_v40 h_v42 h_v43 dropping h_v33 h_v35 h_v37 h_v39 hinv5 s5 v33 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_same v40 v26 with h_v40 h_v26 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v45, s7, hinv7, h_v45⟩ growing hG carrying h_v2 h_v9 h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v40 h_v42 h_v44 hinv6 s6 v40 v42 v44
  pat_same v9 v45 with h_v9 h_v45 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v2 as ⟨v47, v48, x_v47, x_v48, h_v47, h_v48, hn_v47, hn_v48⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v47 as ⟨v50, v51, x_v50, x_v51, h_v50, h_v51, hn_v50, hn_v51⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2eindexof.constant s7 hinv7 h64 as ⟨v55, s8, hinv8, h_v55⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v48 h_v51 h_v53 h_v54 dropping h_v2 h_v45 h_v47 h_v50 h_v9 hinv7 s7 v2 v45 v47 v50 v9
  pat_same v53 v55 with h_v53 h_v55 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_same v54 v22 with h_v54 h_v22 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v51 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v62, s9, hinv9, h_v62⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v48 h_v58 h_v60 h_v61 dropping h_v51 h_v53 h_v54 h_v55 h_v57 hinv8 s8 v51 v53 v54 v55 v57
  pat_same v60 v62 with h_v60 h_v62 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_same v61 v36 with h_v61 h_v36 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v58 as ⟨v64, v65, x_v64, x_v65, h_v64, h_v65, hn_v64, hn_v65⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_unapply h_v64 as ⟨v67, v68, x_v67, x_v68, h_v67, h_v68, hn_v67, hn_v68⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v69, s10, hinv10, h_v69⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v48 h_v65 h_v67 h_v68 dropping h_v58 h_v60 h_v61 h_v62 h_v64 hinv9 s9 v58 v60 v61 v62 v64
  pat_same v67 v69 with h_v67 h_v69 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_same v68 v43 with h_v68 h_v43 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  pat_same v65 v26 with h_v65 h_v26 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v70, s11, hinv11, h_v70⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v48 dropping h_v65 h_v67 h_v68 h_v69 hinv10 s10 v65 v67 v68 v69
  pat_same v48 v70 with h_v48 h_v70 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  store_step with ih.eo__24str_5fis_5fempty s11 v26 _ hinv11 h64 (hG.rem hrem) h_v26 as ⟨v71, s12, hinv12, h_v71⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v48 h_v70 hinv11 s11 v48 v70
  store_step with Store.literal_boolean_spec s12 true hinv12 h64 as ⟨v72, s13, hinv13, h_v72⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v71 dropping hinv12 s12
  have h_req_v123 := (show requires_5_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s13 v71 v72 v43 v29 v22 v26 v36 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_5_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s13
    req_same v71 v72 with h_v71 h_v72 using hinv13 hG
    req_stuck h_v71 as hq_v71 using hinv13 hG
    store_step with ih.eo__24str_5fvalue_5flen s13 v43 _ hinv13 h64 (hG.rem hrem) h_v43 as ⟨v73, s14, hinv14, h_v73⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v71 h_v72 hinv13 s13 v71 v72
    step as ⟨e_v74, he_v74⟩
    store_step with Store.builtin_spec_is_z s14 e_v74 (by rw [he_v74]; rfl) h_v73 hinv14 h64 as ⟨v74, s15, hinv15, h_v74⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v73 he_v74 hinv14 e_v74 s14 v73
    store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v75, s16, hinv16, h_v75⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v74 dropping hinv15 s15
    have h_req_v122 := (show requires_4_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s16 v74 v75 v29 v43 v22 v26 v36 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_4_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s16
      req_same v74 v75 with h_v74 h_v75 using hinv16 hG
      req_stuck h_v74 as hq_v74 using hinv16 hG
      store_step with ih.eo__24str_5fvalue_5flen s16 v29 _ hinv16 h64 (hG.rem hrem) h_v29 as ⟨v76, s17, hinv17, h_v76⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v74 h_v75 hinv16 s16 v74 v75
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v77, s18, hinv18, h_v77⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 dropping hinv17 s17
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v78, s19, hinv19, h_v78⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v77 dropping hinv18 s18
      step as ⟨e_v79, he_v79⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s19 e_v79 (by rw [he_v79]; rfl) h_v78 h_v29 hinv19 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v79, s20, hinv20, h_v79⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v77 dropping h_v78 he_v79 hinv19 e_v79 s19 v78
      store_step with ih.eo__24str_5fflatten s20 v79 _ hinv20 h64 (hG.rem hrem) h_v79 as ⟨v80, s21, hinv21, h_v80⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v77 dropping h_v79 hinv20 s20 v79
      step as ⟨e_v81, he_v81⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s21 e_v81 (by rw [he_v81]; rfl) h_v77 h_v80 hinv21 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v81, s22, hinv22, h_v81⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 dropping h_v77 h_v80 he_v81 hinv21 e_v81 s21 v77 v80
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v82, s23, hinv23, h_v82⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v81 dropping hinv22 s22
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v83, s24, hinv24, h_v83⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v81 h_v82 dropping hinv23 s23
      step as ⟨e_v84, he_v84⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v84 (by rw [he_v84]; rfl) h_v83 h_v43 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v84, s25, hinv25, h_v84⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v81 h_v82 dropping h_v83 he_v84 hinv24 e_v84 s24 v83
      store_step with ih.eo__24str_5fflatten s25 v84 _ hinv25 h64 (hG.rem hrem) h_v84 as ⟨v85, s26, hinv26, h_v85⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v81 h_v82 dropping h_v84 hinv25 s25 v84
      step as ⟨e_v86, he_v86⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v86 (by rw [he_v86]; rfl) h_v82 h_v85 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v86, s27, hinv27, h_v86⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 h_v81 dropping h_v82 h_v85 he_v86 hinv26 e_v86 s26 v82 v85
      store_step with ih.eo__24str_5foverlap_5frec s27 v81 v86 _ _ hinv27 h64 (hG.rem hrem) h_v81 h_v86 as ⟨v87, s28, hinv28, h_v87⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v76 dropping h_v81 h_v86 hinv27 s27 v81 v86
      step as ⟨e_v88, he_v88⟩
      store_step with Store.builtin_spec_gt s28 e_v88 (by rw [he_v88]; rfl) h_v76 h_v87 hinv28 h64 as ⟨v88, s29, hinv29, h_v88⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v76 h_v87 he_v88 hinv28 e_v88 s28 v76 v87
      store_step with Store.literal_boolean_spec s29 false hinv29 h64 as ⟨v89, s30, hinv30, h_v89⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v88 dropping hinv29 s29
      have h_req_v121 := (show requires_2_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s30 v88 v89 v22 v29 v26 v36 v43 ⦃ r s' => s'.Inv ∧ s30.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_2_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s30
        req_same v88 v89 with h_v88 h_v89 using hinv30 hG
        req_stuck h_v88 as hq_v88 using hinv30 hG
        store_step with CtorSpec.eo__3d.constant s30 hinv30 h64 as ⟨v90, s31, hinv31, h_v90⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 dropping h_v88 h_v89 hinv30 s30 v88 v89
        store_step with CtorSpec.eo_str_2eindexof.constant s31 hinv31 h64 as ⟨v91, s32, hinv32, h_v91⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v90 dropping hinv31 s31
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v92, s33, hinv33, h_v92⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v90 h_v91 dropping hinv32 s32
        store_step with Store.apply_rep s33 v92 v22 _ _ hinv33 h64 h_v92 h_v22 (by ns_tac) (by ns_tac) as ⟨v93, s34, hinv34, h_v93⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v90 h_v91 dropping h_v92 hinv33 s33 v92
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v94, s35, hinv35, h_v94⟩ growing hG carrying h_v22 h_v26 h_v29 h_v36 h_v43 h_v90 h_v91 h_v93 dropping hinv34 s34
        store_step with Store.apply_rep s35 v94 v29 _ _ hinv35 h64 h_v94 h_v29 (by ns_tac) (by ns_tac) as ⟨v95, s36, hinv36, h_v95⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v91 h_v93 dropping h_v29 h_v94 hinv35 s35 v29 v94
        store_step with Store.apply_rep s36 v95 v26 _ _ hinv36 h64 h_v95 h_v26 (by ns_tac) (by ns_tac) as ⟨v96, s37, hinv37, h_v96⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v91 h_v93 dropping h_v95 hinv36 s36 v95
        store_step with Store.apply_rep s37 v93 v96 _ _ hinv37 h64 h_v93 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s38, hinv38, h_v97⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v91 dropping h_v93 h_v96 hinv37 s37 v93 v96
        store_step with Store.apply_rep s38 v91 v97 _ _ hinv38 h64 h_v91 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s39, hinv39, h_v98⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 dropping h_v91 h_v97 hinv38 s38 v91 v97
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v99, s40, hinv40, h_v99⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v98 dropping hinv39 s39
        store_step with Store.apply_rep s40 v99 v36 _ _ hinv40 h64 h_v99 h_v36 (by ns_tac) (by ns_tac) as ⟨v100, s41, hinv41, h_v100⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v98 dropping h_v99 hinv40 s40 v99
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v101, s42, hinv42, h_v101⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v98 h_v100 dropping hinv41 s41
        store_step with Store.apply_rep s42 v101 v43 _ _ hinv42 h64 h_v101 h_v43 (by ns_tac) (by ns_tac) as ⟨v102, s43, hinv43, h_v102⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v98 h_v100 dropping h_v101 hinv42 s42 v101
        store_step with Store.apply_rep s43 v102 v26 _ _ hinv43 h64 h_v102 h_v26 (by ns_tac) (by ns_tac) as ⟨v103, s44, hinv44, h_v103⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v98 h_v100 dropping h_v102 hinv43 s43 v102
        store_step with Store.apply_rep s44 v100 v103 _ _ hinv44 h64 h_v100 h_v103 (by ns_tac) (by ns_tac) as ⟨v104, s45, hinv45, h_v104⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v98 dropping h_v100 h_v103 hinv44 s44 v100 v103
        store_step with Store.apply_rep s45 v98 v104 _ _ hinv45 h64 h_v98 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s46, hinv46, h_v105⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 dropping h_v104 h_v98 hinv45 s45 v104 v98
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by rfl) hinv46 h64 as ⟨v106, s47, hinv47, h_v106⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 h_v105 dropping hinv46 s46
        store_step with Store.apply_rep s47 v105 v106 _ _ hinv47 h64 h_v105 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s48, hinv48, h_v107⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v90 dropping h_v105 h_v106 hinv47 s47 v105 v106
        store_step with Store.apply_rep s48 v90 v107 _ _ hinv48 h64 h_v90 h_v107 (by ns_tac) (by ns_tac) as ⟨v108, s49, hinv49, h_v108⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 dropping h_v107 h_v90 hinv48 s48 v107 v90
        store_step with CtorSpec.eo_str_2eindexof.constant s49 hinv49 h64 as ⟨v109, s50, hinv50, h_v109⟩ growing hG carrying h_v22 h_v26 h_v36 h_v43 h_v108 dropping hinv49 s49
        store_step with Store.apply_rep s50 v109 v22 _ _ hinv50 h64 h_v109 h_v22 (by ns_tac) (by ns_tac) as ⟨v110, s51, hinv51, h_v110⟩ growing hG carrying h_v26 h_v36 h_v43 h_v108 dropping h_v109 h_v22 hinv50 s50 v109 v22
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v111, s52, hinv52, h_v111⟩ growing hG carrying h_v26 h_v36 h_v43 h_v108 h_v110 dropping hinv51 s51
        store_step with Store.apply_rep s52 v111 v36 _ _ hinv52 h64 h_v111 h_v36 (by ns_tac) (by ns_tac) as ⟨v112, s53, hinv53, h_v112⟩ growing hG carrying h_v26 h_v43 h_v108 h_v110 dropping h_v111 h_v36 hinv52 s52 v111 v36
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s53 hinv53 h64 as ⟨v113, s54, hinv54, h_v113⟩ growing hG carrying h_v26 h_v43 h_v108 h_v110 h_v112 dropping hinv53 s53
        store_step with Store.apply_rep s54 v113 v43 _ _ hinv54 h64 h_v113 h_v43 (by ns_tac) (by ns_tac) as ⟨v114, s55, hinv55, h_v114⟩ growing hG carrying h_v26 h_v108 h_v110 h_v112 dropping h_v113 h_v43 hinv54 s54 v113 v43
        store_step with Store.apply_rep s55 v114 v26 _ _ hinv55 h64 h_v114 h_v26 (by ns_tac) (by ns_tac) as ⟨v115, s56, hinv56, h_v115⟩ growing hG carrying h_v108 h_v110 h_v112 dropping h_v114 h_v26 hinv55 s55 v114 v26
        store_step with Store.apply_rep s56 v112 v115 _ _ hinv56 h64 h_v112 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s57, hinv57, h_v116⟩ growing hG carrying h_v108 h_v110 dropping h_v112 h_v115 hinv56 s56 v112 v115
        store_step with Store.apply_rep s57 v110 v116 _ _ hinv57 h64 h_v110 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s58, hinv58, h_v117⟩ growing hG carrying h_v108 dropping h_v110 h_v116 hinv57 s57 v110 v116
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by rfl) hinv58 h64 as ⟨v118, s59, hinv59, h_v118⟩ growing hG carrying h_v108 h_v117 dropping hinv58 s58
        store_step with Store.apply_rep s59 v117 v118 _ _ hinv59 h64 h_v117 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s60, hinv60, h_v119⟩ growing hG carrying h_v108 dropping h_v117 h_v118 hinv59 s59 v117 v118
        store_step with Store.apply_rep s60 v108 v119 _ _ hinv60 h64 h_v108 h_v119 (by ns_tac) (by ns_tac) as ⟨v120, s61, hinv61, h_v120⟩ growing hG carrying dropping h_v108 h_v119 hinv60 s60 v108 v119
        req_done hinv61 hG with h_v120 using hq_v88)
      store_step with h_req_v121 as ⟨v121, s62, hinv62, h_v121⟩ growing hG carrying dropping h_req_v121 h_v22 h_v26 h_v29 h_v36 h_v43 h_v88 h_v89 hinv30 s30 v22 v26 v29 v36 v43 v88 v89
      req_done hinv62 hG with h_v121 using hq_v74)
    store_step with h_req_v122 as ⟨v122, s63, hinv63, h_v122⟩ growing hG carrying dropping h_req_v122 h_v22 h_v26 h_v29 h_v36 h_v43 h_v74 h_v75 hinv16 s16 v22 v26 v29 v36 v43 v74 v75
    req_done hinv63 hG with h_v122 using hq_v71)
  store_step with h_req_v123 as ⟨v123, s64, hinv64, h_v123⟩ growing hG carrying dropping h_req_v123 h_v22 h_v26 h_v29 h_v36 h_v43 h_v71 h_v72 hinv13 s13 v22 v26 v29 v36 v43 v71 v72
  case_done hinv64 hG with h_v123 in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15 hn_v18 hn_v19 hn_v21 hn_v22 hn_v25 hn_v26 hn_v28 hn_v29 hn_v32 hn_v33 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v47 hn_v48 hn_v50 hn_v51 hn_v53 hn_v54 hn_v57 hn_v58 hn_v60 hn_v61 hn_v64 hn_v65 hn_v67 hn_v68

/-- logos's `__eo_prog_str_overlap_endpoints_indexof` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_overlap_endpoints_indexof x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_overlap_endpoints_indexof
  unfold EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_overlap_endpoints_indexof x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_overlap_endpoints_indexof.case_0

theorem eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_overlap_endpoints_indexof x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2970000 in
theorem case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_overlap_endpoints_replace.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_overlap_endpoints_replace.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2ereplace.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 h_v15 dropping h_v11 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v11 v4 v5 v6 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v18 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v21 h_v22 dropping h_v14 h_v15 h_v16 h_v18 hinv2 s2 v14 v15 v16 v18
  pat_same v21 v23 with h_v21 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v19 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying h_v2 h_v9 h_v12 h_v22 h_v26 h_v28 h_v29 dropping h_v19 h_v21 h_v23 h_v25 hinv3 s3 v19 v21 v23 v25
  pat_same v28 v30 with h_v28 h_v30 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v26 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v37, s5, hinv5, h_v37⟩ growing hG carrying h_v2 h_v9 h_v12 h_v22 h_v29 h_v33 h_v35 h_v36 dropping h_v26 h_v28 h_v30 h_v32 hinv4 s4 v26 v28 v30 v32
  pat_same v35 v37 with h_v35 h_v37 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v12 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v44, s6, hinv6, h_v44⟩ growing hG carrying h_v2 h_v9 h_v22 h_v29 h_v33 h_v36 h_v40 h_v42 h_v43 dropping h_v12 h_v35 h_v37 h_v39 hinv5 s5 v12 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v40 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v51, s7, hinv7, h_v51⟩ growing hG carrying h_v2 h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v47 h_v49 h_v50 dropping h_v40 h_v42 h_v44 h_v46 hinv6 s6 v40 v42 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v47 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v58, s8, hinv8, h_v58⟩ growing hG carrying h_v2 h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v54 h_v56 h_v57 dropping h_v47 h_v49 h_v51 h_v53 hinv7 s7 v47 v49 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v54 v33 with h_v54 h_v33 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v2 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v65, s9, hinv9, h_v65⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v61 h_v63 h_v64 dropping h_v2 h_v54 h_v56 h_v58 h_v60 hinv8 s8 v2 v54 v56 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v64 v22 with h_v64 h_v22 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v61 as ⟨v67, v68, x_v67, x_v68, h_v67, h_v68, hn_v67, hn_v68⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v67 as ⟨v70, v71, x_v70, x_v71, h_v70, h_v71, hn_v70, hn_v71⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v72, s10, hinv10, h_v72⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v68 h_v70 h_v71 dropping h_v61 h_v63 h_v64 h_v65 h_v67 hinv9 s9 v61 v63 v64 v65 v67
  pat_same v70 v72 with h_v70 h_v72 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v71 as ⟨v74, v75, x_v74, x_v75, h_v74, h_v75, hn_v74, hn_v75⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v74 as ⟨v77, v78, x_v77, x_v78, h_v77, h_v78, hn_v77, hn_v78⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v77 as ⟨v80, v81, x_v80, x_v81, h_v80, h_v81, hn_v80, hn_v81⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2ereplace.constant s10 hinv10 h64 as ⟨v82, s11, hinv11, h_v82⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v68 h_v75 h_v78 h_v80 h_v81 dropping h_v70 h_v71 h_v72 h_v74 h_v77 hinv10 s10 v70 v71 v72 v74 v77
  pat_same v80 v82 with h_v80 h_v82 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v81 v29 with h_v81 h_v29 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v78 as ⟨v84, v85, x_v84, x_v85, h_v84, h_v85, hn_v84, hn_v85⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v84 as ⟨v87, v88, x_v87, x_v88, h_v87, h_v88, hn_v87, hn_v88⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v89, s12, hinv12, h_v89⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v68 h_v75 h_v85 h_v87 h_v88 dropping h_v78 h_v80 h_v81 h_v82 h_v84 hinv11 s11 v78 v80 v81 v82 v84
  pat_same v87 v89 with h_v87 h_v89 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v88 v43 with h_v88 h_v43 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v85 as ⟨v91, v92, x_v91, x_v92, h_v91, h_v92, hn_v91, hn_v92⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v91 as ⟨v94, v95, x_v94, x_v95, h_v94, h_v95, hn_v94, hn_v95⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v96, s13, hinv13, h_v96⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v68 h_v75 h_v92 h_v94 h_v95 dropping h_v85 h_v87 h_v88 h_v89 h_v91 hinv12 s12 v85 v87 v88 v89 v91
  pat_same v94 v96 with h_v94 h_v96 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v95 v50 with h_v95 h_v50 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v92 as ⟨v98, v99, x_v98, x_v99, h_v98, h_v99, hn_v98, hn_v99⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v98 as ⟨v101, v102, x_v101, x_v102, h_v101, h_v102, hn_v101, hn_v102⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v103, s14, hinv14, h_v103⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v68 h_v75 h_v99 h_v101 h_v102 dropping h_v92 h_v94 h_v95 h_v96 h_v98 hinv13 s13 v92 v94 v95 v96 v98
  pat_same v101 v103 with h_v101 h_v103 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v102 v57 with h_v102 h_v57 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v99 v33 with h_v99 h_v33 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v75 v9 with h_v75 h_v9 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v68 as ⟨v105, v106, x_v105, x_v106, h_v105, h_v106, hn_v105, hn_v106⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_unapply h_v105 as ⟨v108, v109, x_v108, x_v109, h_v108, h_v109, hn_v108, hn_v109⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v110, s15, hinv15, h_v110⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v106 h_v108 h_v109 dropping h_v101 h_v102 h_v103 h_v105 h_v68 h_v75 h_v99 hinv14 s14 v101 v102 v103 v105 v68 v75 v99
  pat_same v108 v110 with h_v108 h_v110 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v109 v36 with h_v109 h_v36 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  pat_same v106 v33 with h_v106 h_v33 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  store_step with ih.eo__24str_5fis_5fempty s15 v33 _ hinv15 h64 (hG.rem hrem) h_v33 as ⟨v111, s16, hinv16, h_v111⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v106 h_v108 h_v109 h_v110 hinv15 s15 v106 v108 v109 v110
  store_step with Store.literal_boolean_spec s16 true hinv16 h64 as ⟨v112, s17, hinv17, h_v112⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v111 dropping hinv16 s16
  have h_req_v194 := (show requires_8_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s17 v111 v112 v43 v57 v22 v36 v29 v33 v50 v9 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_8_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s17
    req_same v111 v112 with h_v111 h_v112 using hinv17 hG
    req_stuck h_v111 as hq_v111 using hinv17 hG
    store_step with ih.eo__24str_5fvalue_5flen s17 v43 _ hinv17 h64 (hG.rem hrem) h_v43 as ⟨v113, s18, hinv18, h_v113⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v111 h_v112 hinv17 s17 v111 v112
    step as ⟨e_v114, he_v114⟩
    store_step with Store.builtin_spec_is_z s18 e_v114 (by rw [he_v114]; rfl) h_v113 hinv18 h64 as ⟨v114, s19, hinv19, h_v114⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v113 he_v114 hinv18 e_v114 s18 v113
    store_step with Store.literal_boolean_spec s19 true hinv19 h64 as ⟨v115, s20, hinv20, h_v115⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v114 dropping hinv19 s19
    have h_req_v193 := (show requires_7_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s20 v114 v115 v57 v22 v43 v36 v29 v33 v50 v9 ⦃ r s' => s'.Inv ∧ s20.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_7_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s20
      req_same v114 v115 with h_v114 h_v115 using hinv20 hG
      req_stuck h_v114 as hq_v114 using hinv20 hG
      store_step with ih.eo__24str_5fvalue_5flen s20 v57 _ hinv20 h64 (hG.rem hrem) h_v57 as ⟨v116, s21, hinv21, h_v116⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v114 h_v115 hinv20 s20 v114 v115
      step as ⟨e_v117, he_v117⟩
      store_step with Store.builtin_spec_is_z s21 e_v117 (by rw [he_v117]; rfl) h_v116 hinv21 h64 as ⟨v117, s22, hinv22, h_v117⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v116 he_v117 hinv21 e_v117 s21 v116
      store_step with Store.literal_boolean_spec s22 true hinv22 h64 as ⟨v118, s23, hinv23, h_v118⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v117 dropping hinv22 s22
      have h_req_v192 := (show requires_6_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s23 v117 v118 v22 v43 v36 v57 v29 v33 v50 v9 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_6_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s23
        req_same v117 v118 with h_v117 h_v118 using hinv23 hG
        req_stuck h_v117 as hq_v117 using hinv23 hG
        store_step with ih.eo__24str_5fvalue_5flen s23 v22 _ hinv23 h64 (hG.rem hrem) h_v22 as ⟨v119, s24, hinv24, h_v119⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v117 h_v118 hinv23 s23 v117 v118
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v120, s25, hinv25, h_v120⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 dropping hinv24 s24
        step as ⟨e_v121, he_v121⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v121 (by rw [he_v121]; rfl) h_v120 h_v22 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v121, s26, hinv26, h_v121⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 dropping h_v120 he_v121 hinv25 e_v121 s25 v120
        store_step with ih.eo__24str_5fflatten s26 v121 _ hinv26 h64 (hG.rem hrem) h_v121 as ⟨v122, s27, hinv27, h_v122⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 dropping h_v121 hinv26 s26 v121
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s27 hinv27 h64 as ⟨v123, s28, hinv28, h_v123⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 h_v122 dropping hinv27 s27
        step as ⟨e_v124, he_v124⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s28 e_v124 (by rw [he_v124]; rfl) h_v123 h_v43 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v124, s29, hinv29, h_v124⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 h_v122 dropping h_v123 he_v124 hinv28 e_v124 s28 v123
        store_step with ih.eo__24str_5fflatten s29 v124 _ hinv29 h64 (hG.rem hrem) h_v124 as ⟨v125, s30, hinv30, h_v125⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 h_v122 dropping h_v124 hinv29 s29 v124
        store_step with ih.eo__24str_5foverlap_5frec s30 v122 v125 _ _ hinv30 h64 (hG.rem hrem) h_v122 h_v125 as ⟨v126, s31, hinv31, h_v126⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v119 dropping h_v122 h_v125 hinv30 s30 v122 v125
        step as ⟨e_v127, he_v127⟩
        store_step with Store.builtin_spec_gt s31 e_v127 (by rw [he_v127]; rfl) h_v119 h_v126 hinv31 h64 as ⟨v127, s32, hinv32, h_v127⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v119 h_v126 he_v127 hinv31 e_v127 s31 v119 v126
        store_step with Store.literal_boolean_spec s32 false hinv32 h64 as ⟨v128, s33, hinv33, h_v128⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v127 dropping hinv32 s32
        have h_req_v191 := (show requires_5_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s33 v127 v128 v36 v57 v22 v29 v33 v43 v50 v9 ⦃ r s' => s'.Inv ∧ s33.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold requires_5_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s33
          req_same v127 v128 with h_v127 h_v128 using hinv33 hG
          req_stuck h_v127 as hq_v127 using hinv33 hG
          store_step with ih.eo__24str_5fvalue_5flen s33 v36 _ hinv33 h64 (hG.rem hrem) h_v36 as ⟨v129, s34, hinv34, h_v129⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v127 h_v128 hinv33 s33 v127 v128
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v130, s35, hinv35, h_v130⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 dropping hinv34 s34
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v131, s36, hinv36, h_v131⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v130 dropping hinv35 s35
          step as ⟨e_v132, he_v132⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s36 e_v132 (by rw [he_v132]; rfl) h_v131 h_v36 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v132, s37, hinv37, h_v132⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v130 dropping h_v131 he_v132 hinv36 e_v132 s36 v131
          store_step with ih.eo__24str_5fflatten s37 v132 _ hinv37 h64 (hG.rem hrem) h_v132 as ⟨v133, s38, hinv38, h_v133⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v130 dropping h_v132 hinv37 s37 v132
          step as ⟨e_v134, he_v134⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s38 e_v134 (by rw [he_v134]; rfl) h_v130 h_v133 hinv38 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v134, s39, hinv39, h_v134⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 dropping h_v130 h_v133 he_v134 hinv38 e_v134 s38 v130 v133
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v135, s40, hinv40, h_v135⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v134 dropping hinv39 s39
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v136, s41, hinv41, h_v136⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v134 h_v135 dropping hinv40 s40
          step as ⟨e_v137, he_v137⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v137 (by rw [he_v137]; rfl) h_v136 h_v57 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v137, s42, hinv42, h_v137⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v134 h_v135 dropping h_v136 he_v137 hinv41 e_v137 s41 v136
          store_step with ih.eo__24str_5fflatten s42 v137 _ hinv42 h64 (hG.rem hrem) h_v137 as ⟨v138, s43, hinv43, h_v138⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v134 h_v135 dropping h_v137 hinv42 s42 v137
          step as ⟨e_v139, he_v139⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v139 (by rw [he_v139]; rfl) h_v135 h_v138 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v139, s44, hinv44, h_v139⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 h_v134 dropping h_v135 h_v138 he_v139 hinv43 e_v139 s43 v135 v138
          store_step with ih.eo__24str_5foverlap_5frec s44 v134 v139 _ _ hinv44 h64 (hG.rem hrem) h_v134 h_v139 as ⟨v140, s45, hinv45, h_v140⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v129 dropping h_v134 h_v139 hinv44 s44 v134 v139
          step as ⟨e_v141, he_v141⟩
          store_step with Store.builtin_spec_gt s45 e_v141 (by rw [he_v141]; rfl) h_v129 h_v140 hinv45 h64 as ⟨v141, s46, hinv46, h_v141⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v129 h_v140 he_v141 hinv45 e_v141 s45 v129 v140
          store_step with Store.literal_boolean_spec s46 false hinv46 h64 as ⟨v142, s47, hinv47, h_v142⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v141 dropping hinv46 s46
          have h_req_v190 := (show requires_3_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s47 v141 v142 v22 v29 v36 v33 v43 v50 v57 v9 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold requires_3_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s47
            req_same v141 v142 with h_v141 h_v142 using hinv47 hG
            req_stuck h_v141 as hq_v141 using hinv47 hG
            store_step with CtorSpec.eo__3d.constant s47 hinv47 h64 as ⟨v143, s48, hinv48, h_v143⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v141 h_v142 hinv47 s47 v141 v142
            store_step with CtorSpec.eo_str_2ereplace.constant s48 hinv48 h64 as ⟨v144, s49, hinv49, h_v144⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 dropping hinv48 s48
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v145, s50, hinv50, h_v145⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 dropping hinv49 s49
            store_step with Store.apply_rep s50 v145 v22 _ _ hinv50 h64 h_v145 h_v22 (by ns_tac) (by ns_tac) as ⟨v146, s51, hinv51, h_v146⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 dropping h_v145 hinv50 s50 v145
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v147, s52, hinv52, h_v147⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 h_v146 dropping hinv51 s51
            store_step with Store.apply_rep s52 v147 v29 _ _ hinv52 h64 h_v147 h_v29 (by ns_tac) (by ns_tac) as ⟨v148, s53, hinv53, h_v148⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 h_v146 dropping h_v147 hinv52 s52 v147
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s53 hinv53 h64 as ⟨v149, s54, hinv54, h_v149⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 h_v146 h_v148 dropping hinv53 s53
            store_step with Store.apply_rep s54 v149 v36 _ _ hinv54 h64 h_v149 h_v36 (by ns_tac) (by ns_tac) as ⟨v150, s55, hinv55, h_v150⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 h_v146 h_v148 dropping h_v149 hinv54 s54 v149
            store_step with Store.apply_rep s55 v150 v33 _ _ hinv55 h64 h_v150 h_v33 (by ns_tac) (by ns_tac) as ⟨v151, s56, hinv56, h_v151⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 h_v146 h_v148 dropping h_v150 hinv55 s55 v150
            store_step with Store.apply_rep s56 v148 v151 _ _ hinv56 h64 h_v148 h_v151 (by ns_tac) (by ns_tac) as ⟨v152, s57, hinv57, h_v152⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 h_v146 dropping h_v148 h_v151 hinv56 s56 v148 v151
            store_step with Store.apply_rep s57 v146 v152 _ _ hinv57 h64 h_v146 h_v152 (by ns_tac) (by ns_tac) as ⟨v153, s58, hinv58, h_v153⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v144 dropping h_v146 h_v152 hinv57 s57 v146 v152
            store_step with Store.apply_rep s58 v144 v153 _ _ hinv58 h64 h_v144 h_v153 (by ns_tac) (by ns_tac) as ⟨v154, s59, hinv59, h_v154⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 dropping h_v144 h_v153 hinv58 s58 v144 v153
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s59 hinv59 h64 as ⟨v155, s60, hinv60, h_v155⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 dropping hinv59 s59
            store_step with Store.apply_rep s60 v155 v43 _ _ hinv60 h64 h_v155 h_v43 (by ns_tac) (by ns_tac) as ⟨v156, s61, hinv61, h_v156⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 dropping h_v155 hinv60 s60 v155
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s61 hinv61 h64 as ⟨v157, s62, hinv62, h_v157⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 h_v156 dropping hinv61 s61
            store_step with Store.apply_rep s62 v157 v50 _ _ hinv62 h64 h_v157 h_v50 (by ns_tac) (by ns_tac) as ⟨v158, s63, hinv63, h_v158⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 h_v156 dropping h_v157 hinv62 s62 v157
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v159, s64, hinv64, h_v159⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 h_v156 h_v158 dropping hinv63 s63
            store_step with Store.apply_rep s64 v159 v57 _ _ hinv64 h64 h_v159 h_v57 (by ns_tac) (by ns_tac) as ⟨v160, s65, hinv65, h_v160⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 h_v156 h_v158 dropping h_v159 hinv64 s64 v159
            store_step with Store.apply_rep s65 v160 v33 _ _ hinv65 h64 h_v160 h_v33 (by ns_tac) (by ns_tac) as ⟨v161, s66, hinv66, h_v161⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 h_v156 h_v158 dropping h_v160 hinv65 s65 v160
            store_step with Store.apply_rep s66 v158 v161 _ _ hinv66 h64 h_v158 h_v161 (by ns_tac) (by ns_tac) as ⟨v162, s67, hinv67, h_v162⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 h_v156 dropping h_v158 h_v161 hinv66 s66 v158 v161
            store_step with Store.apply_rep s67 v156 v162 _ _ hinv67 h64 h_v156 h_v162 (by ns_tac) (by ns_tac) as ⟨v163, s68, hinv68, h_v163⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 h_v154 dropping h_v156 h_v162 hinv67 s67 v156 v162
            store_step with Store.apply_rep s68 v154 v163 _ _ hinv68 h64 h_v154 h_v163 (by ns_tac) (by ns_tac) as ⟨v164, s69, hinv69, h_v164⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 dropping h_v154 h_v163 hinv68 s68 v154 v163
            store_step with Store.apply_rep s69 v164 v9 _ _ hinv69 h64 h_v164 h_v9 (by ns_tac) (by ns_tac) as ⟨v165, s70, hinv70, h_v165⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v143 dropping h_v164 hinv69 s69 v164
            store_step with Store.apply_rep s70 v143 v165 _ _ hinv70 h64 h_v143 h_v165 (by ns_tac) (by ns_tac) as ⟨v166, s71, hinv71, h_v166⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 dropping h_v143 h_v165 hinv70 s70 v143 v165
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v167, s72, hinv72, h_v167⟩ growing hG carrying h_v9 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v166 dropping hinv71 s71
            store_step with Store.apply_rep s72 v167 v22 _ _ hinv72 h64 h_v167 h_v22 (by ns_tac) (by ns_tac) as ⟨v168, s73, hinv73, h_v168⟩ growing hG carrying h_v9 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v166 dropping h_v167 h_v22 hinv72 s72 v167 v22
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v169, s74, hinv74, h_v169⟩ growing hG carrying h_v9 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v166 h_v168 dropping hinv73 s73
            store_step with CtorSpec.eo_str_2ereplace.constant s74 hinv74 h64 as ⟨v170, s75, hinv75, h_v170⟩ growing hG carrying h_v9 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v166 h_v168 h_v169 dropping hinv74 s74
            store_step with Store.apply_rep s75 v170 v29 _ _ hinv75 h64 h_v170 h_v29 (by ns_tac) (by ns_tac) as ⟨v171, s76, hinv76, h_v171⟩ growing hG carrying h_v9 h_v33 h_v36 h_v43 h_v50 h_v57 h_v166 h_v168 h_v169 dropping h_v170 h_v29 hinv75 s75 v170 v29
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s76 hinv76 h64 as ⟨v172, s77, hinv77, h_v172⟩ growing hG carrying h_v9 h_v33 h_v36 h_v43 h_v50 h_v57 h_v166 h_v168 h_v169 h_v171 dropping hinv76 s76
            store_step with Store.apply_rep s77 v172 v43 _ _ hinv77 h64 h_v172 h_v43 (by ns_tac) (by ns_tac) as ⟨v173, s78, hinv78, h_v173⟩ growing hG carrying h_v9 h_v33 h_v36 h_v50 h_v57 h_v166 h_v168 h_v169 h_v171 dropping h_v172 h_v43 hinv77 s77 v172 v43
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v174, s79, hinv79, h_v174⟩ growing hG carrying h_v9 h_v33 h_v36 h_v50 h_v57 h_v166 h_v168 h_v169 h_v171 h_v173 dropping hinv78 s78
            store_step with Store.apply_rep s79 v174 v50 _ _ hinv79 h64 h_v174 h_v50 (by ns_tac) (by ns_tac) as ⟨v175, s80, hinv80, h_v175⟩ growing hG carrying h_v9 h_v33 h_v36 h_v57 h_v166 h_v168 h_v169 h_v171 h_v173 dropping h_v174 h_v50 hinv79 s79 v174 v50
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v176, s81, hinv81, h_v176⟩ growing hG carrying h_v9 h_v33 h_v36 h_v57 h_v166 h_v168 h_v169 h_v171 h_v173 h_v175 dropping hinv80 s80
            store_step with Store.apply_rep s81 v176 v57 _ _ hinv81 h64 h_v176 h_v57 (by ns_tac) (by ns_tac) as ⟨v177, s82, hinv82, h_v177⟩ growing hG carrying h_v9 h_v33 h_v36 h_v166 h_v168 h_v169 h_v171 h_v173 h_v175 dropping h_v176 h_v57 hinv81 s81 v176 v57
            store_step with Store.apply_rep s82 v177 v33 _ _ hinv82 h64 h_v177 h_v33 (by ns_tac) (by ns_tac) as ⟨v178, s83, hinv83, h_v178⟩ growing hG carrying h_v9 h_v33 h_v36 h_v166 h_v168 h_v169 h_v171 h_v173 h_v175 dropping h_v177 hinv82 s82 v177
            store_step with Store.apply_rep s83 v175 v178 _ _ hinv83 h64 h_v175 h_v178 (by ns_tac) (by ns_tac) as ⟨v179, s84, hinv84, h_v179⟩ growing hG carrying h_v9 h_v33 h_v36 h_v166 h_v168 h_v169 h_v171 h_v173 dropping h_v175 h_v178 hinv83 s83 v175 v178
            store_step with Store.apply_rep s84 v173 v179 _ _ hinv84 h64 h_v173 h_v179 (by ns_tac) (by ns_tac) as ⟨v180, s85, hinv85, h_v180⟩ growing hG carrying h_v9 h_v33 h_v36 h_v166 h_v168 h_v169 h_v171 dropping h_v173 h_v179 hinv84 s84 v173 v179
            store_step with Store.apply_rep s85 v171 v180 _ _ hinv85 h64 h_v171 h_v180 (by ns_tac) (by ns_tac) as ⟨v181, s86, hinv86, h_v181⟩ growing hG carrying h_v9 h_v33 h_v36 h_v166 h_v168 h_v169 dropping h_v171 h_v180 hinv85 s85 v171 v180
            store_step with Store.apply_rep s86 v181 v9 _ _ hinv86 h64 h_v181 h_v9 (by ns_tac) (by ns_tac) as ⟨v182, s87, hinv87, h_v182⟩ growing hG carrying h_v33 h_v36 h_v166 h_v168 h_v169 dropping h_v181 h_v9 hinv86 s86 v181 v9
            store_step with Store.apply_rep s87 v169 v182 _ _ hinv87 h64 h_v169 h_v182 (by ns_tac) (by ns_tac) as ⟨v183, s88, hinv88, h_v183⟩ growing hG carrying h_v33 h_v36 h_v166 h_v168 dropping h_v169 h_v182 hinv87 s87 v169 v182
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s88 hinv88 h64 as ⟨v184, s89, hinv89, h_v184⟩ growing hG carrying h_v33 h_v36 h_v166 h_v168 h_v183 dropping hinv88 s88
            store_step with Store.apply_rep s89 v184 v36 _ _ hinv89 h64 h_v184 h_v36 (by ns_tac) (by ns_tac) as ⟨v185, s90, hinv90, h_v185⟩ growing hG carrying h_v33 h_v166 h_v168 h_v183 dropping h_v184 h_v36 hinv89 s89 v184 v36
            store_step with Store.apply_rep s90 v185 v33 _ _ hinv90 h64 h_v185 h_v33 (by ns_tac) (by ns_tac) as ⟨v186, s91, hinv91, h_v186⟩ growing hG carrying h_v166 h_v168 h_v183 dropping h_v185 h_v33 hinv90 s90 v185 v33
            store_step with Store.apply_rep s91 v183 v186 _ _ hinv91 h64 h_v183 h_v186 (by ns_tac) (by ns_tac) as ⟨v187, s92, hinv92, h_v187⟩ growing hG carrying h_v166 h_v168 dropping h_v183 h_v186 hinv91 s91 v183 v186
            store_step with Store.apply_rep s92 v168 v187 _ _ hinv92 h64 h_v168 h_v187 (by ns_tac) (by ns_tac) as ⟨v188, s93, hinv93, h_v188⟩ growing hG carrying h_v166 dropping h_v168 h_v187 hinv92 s92 v168 v187
            store_step with Store.apply_rep s93 v166 v188 _ _ hinv93 h64 h_v166 h_v188 (by ns_tac) (by ns_tac) as ⟨v189, s94, hinv94, h_v189⟩ growing hG carrying dropping h_v166 h_v188 hinv93 s93 v166 v188
            req_done hinv94 hG with h_v189 using hq_v141)
          store_step with h_req_v190 as ⟨v190, s95, hinv95, h_v190⟩ growing hG carrying dropping h_req_v190 h_v141 h_v142 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v9 hinv47 s47 v141 v142 v22 v29 v33 v36 v43 v50 v57 v9
          req_done hinv95 hG with h_v190 using hq_v127)
        store_step with h_req_v191 as ⟨v191, s96, hinv96, h_v191⟩ growing hG carrying dropping h_req_v191 h_v127 h_v128 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v9 hinv33 s33 v127 v128 v22 v29 v33 v36 v43 v50 v57 v9
        req_done hinv96 hG with h_v191 using hq_v117)
      store_step with h_req_v192 as ⟨v192, s97, hinv97, h_v192⟩ growing hG carrying dropping h_req_v192 h_v117 h_v118 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v9 hinv23 s23 v117 v118 v22 v29 v33 v36 v43 v50 v57 v9
      req_done hinv97 hG with h_v192 using hq_v114)
    store_step with h_req_v193 as ⟨v193, s98, hinv98, h_v193⟩ growing hG carrying dropping h_req_v193 h_v114 h_v115 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v9 hinv20 s20 v114 v115 v22 v29 v33 v36 v43 v50 v57 v9
    req_done hinv98 hG with h_v193 using hq_v111)
  store_step with h_req_v194 as ⟨v194, s99, hinv99, h_v194⟩ growing hG carrying dropping h_req_v194 h_v111 h_v112 h_v22 h_v29 h_v33 h_v36 h_v43 h_v50 h_v57 h_v9 hinv17 s17 v111 v112 v22 v29 v33 v36 v43 v50 v57 v9
  case_done hinv99 hG with h_v194 in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15 hn_v18 hn_v19 hn_v21 hn_v22 hn_v25 hn_v26 hn_v28 hn_v29 hn_v32 hn_v33 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64 hn_v67 hn_v68 hn_v70 hn_v71 hn_v74 hn_v75 hn_v77 hn_v78 hn_v80 hn_v81 hn_v84 hn_v85 hn_v87 hn_v88 hn_v91 hn_v92 hn_v94 hn_v95 hn_v98 hn_v99 hn_v101 hn_v102 hn_v105 hn_v106 hn_v108 hn_v109

/-- logos's `__eo_prog_str_overlap_endpoints_replace` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_overlap_endpoints_replace x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_overlap_endpoints_replace.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_overlap_endpoints_replace
  unfold EoCases.__eo_prog_str_overlap_endpoints_replace.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_overlap_endpoints_replace x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_overlap_endpoints_replace.case_0

theorem eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_overlap_endpoints_replace x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_overlap_split_ctn.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_overlap_split_ctn.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v16 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v22 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_v2 h_v9 h_v19 h_v23 h_v25 h_v26 dropping h_v16 h_v18 h_v20 h_v22 hinv3 s3 v16 v18 v20 v22
  pat_same v25 v27 with h_v25 h_v27 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v23 as ⟨v29, v30, x_v29, x_v30, h_v29, h_v30, hn_v29, hn_v30⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v29 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_v2 h_v9 h_v19 h_v26 h_v30 h_v32 h_v33 dropping h_v23 h_v25 h_v27 h_v29 hinv4 s4 v23 v25 v27 v29
  pat_same v32 v34 with h_v32 h_v34 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v2 as ⟨v36, v37, x_v36, x_v37, h_v36, h_v37, hn_v36, hn_v37⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v36 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_or.constant s5 hinv5 h64 as ⟨v41, s6, hinv6, h_v41⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v37 h_v39 h_v40 dropping h_v2 h_v32 h_v34 h_v36 hinv5 s5 v2 v32 v34 v36
  pat_same v39 v41 with h_v39 h_v41 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v40 as ⟨v43, v44, x_v43, x_v44, h_v43, h_v44, hn_v43, hn_v44⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s6 hinv6 h64 as ⟨v48, s7, hinv7, h_v48⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v37 h_v44 h_v46 h_v47 dropping h_v39 h_v40 h_v41 h_v43 hinv6 s6 v39 v40 v41 v43
  pat_same v46 v48 with h_v46 h_v48 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_same v47 v19 with h_v47 h_v19 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_same v44 v9 with h_v44 h_v9 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v37 as ⟨v50, v51, x_v50, x_v51, h_v50, h_v51, hn_v50, hn_v51⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_or.constant s7 hinv7 h64 as ⟨v55, s8, hinv8, h_v55⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v51 h_v53 h_v54 dropping h_v37 h_v44 h_v46 h_v47 h_v48 h_v50 hinv7 s7 v37 v44 v46 v47 v48 v50
  pat_same v53 v55 with h_v53 h_v55 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v54 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s8 hinv8 h64 as ⟨v62, s9, hinv9, h_v62⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v51 h_v58 h_v60 h_v61 dropping h_v53 h_v54 h_v55 h_v57 hinv8 s8 v53 v54 v55 v57
  pat_same v60 v62 with h_v60 h_v62 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_same v61 v33 with h_v61 h_v33 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  pat_same v58 v9 with h_v58 h_v9 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with Store.literal_boolean_spec s9 false hinv9 h64 as ⟨v63, s10, hinv10, h_v63⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v51 dropping h_v58 h_v60 h_v61 h_v62 hinv9 s9 v58 v60 v61 v62
  pat_same v51 v63 with h_v51 h_v63 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_overlap_split_ctn.case_0
  store_step with ih.eo__24str_5fis_5fempty s10 v30 _ hinv10 h64 (hG.rem hrem) h_v30 as ⟨v64, s11, hinv11, h_v64⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 dropping h_v51 h_v63 hinv10 s10 v51 v63
  store_step with Store.literal_boolean_spec s11 true hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v64 dropping hinv11 s11
  have h_req_v116 := (show requires_4_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s12 v64 v65 v26 v9 v19 v33 v30 ⦃ r s' => s'.Inv ∧ s12.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_4_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s12
    req_same v64 v65 with h_v64 h_v65 using hinv12 hG
    req_stuck h_v64 as hq_v64 using hinv12 hG
    store_step with ih.eo__24str_5fvalue_5flen s12 v26 _ hinv12 h64 (hG.rem hrem) h_v26 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 dropping h_v64 h_v65 hinv12 s12 v64 v65
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v67, s14, hinv14, h_v67⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 dropping hinv13 s13
    step as ⟨e_v68, he_v68⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s14 e_v68 (by rw [he_v68]; rfl) h_v67 h_v26 hinv14 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v68, s15, hinv15, h_v68⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 dropping h_v67 he_v68 hinv14 e_v68 s14 v67
    store_step with ih.eo__24str_5fflatten s15 v68 _ hinv15 h64 (hG.rem hrem) h_v68 as ⟨v69, s16, hinv16, h_v69⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 dropping h_v68 hinv15 s15 v68
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v70, s17, hinv17, h_v70⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 h_v69 dropping hinv16 s16
    step as ⟨e_v71, he_v71⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s17 e_v71 (by rw [he_v71]; rfl) h_v70 h_v9 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v71, s18, hinv18, h_v71⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 h_v69 dropping h_v70 he_v71 hinv17 e_v71 s17 v70
    store_step with ih.eo__24str_5fflatten s18 v71 _ hinv18 h64 (hG.rem hrem) h_v71 as ⟨v72, s19, hinv19, h_v72⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 h_v69 dropping h_v71 hinv18 s18 v71
    store_step with ih.eo__24str_5foverlap_5frec s19 v69 v72 _ _ hinv19 h64 (hG.rem hrem) h_v69 h_v72 as ⟨v73, s20, hinv20, h_v73⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v66 dropping h_v69 h_v72 hinv19 s19 v69 v72
    step as ⟨e_v74, he_v74⟩
    store_step with Store.builtin_spec_gt s20 e_v74 (by rw [he_v74]; rfl) h_v66 h_v73 hinv20 h64 as ⟨v74, s21, hinv21, h_v74⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 dropping h_v66 h_v73 he_v74 hinv20 e_v74 s20 v66 v73
    store_step with Store.literal_boolean_spec s21 false hinv21 h64 as ⟨v75, s22, hinv22, h_v75⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v74 dropping hinv21 s21
    have h_req_v115 := (show requires_3_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s22 v74 v75 v9 v26 v19 v33 v30 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_3_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s22
      req_same v74 v75 with h_v74 h_v75 using hinv22 hG
      req_stuck h_v74 as hq_v74 using hinv22 hG
      store_step with ih.eo__24str_5fvalue_5flen s22 v9 _ hinv22 h64 (hG.rem hrem) h_v9 as ⟨v76, s23, hinv23, h_v76⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 dropping h_v74 h_v75 hinv22 s22 v74 v75
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v77, s24, hinv24, h_v77⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 dropping hinv23 s23
      step as ⟨e_v78, he_v78⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v78 (by rw [he_v78]; rfl) h_v77 h_v9 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v78, s25, hinv25, h_v78⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 dropping h_v77 he_v78 hinv24 e_v78 s24 v77
      store_step with ih.eo__24str_5fflatten s25 v78 _ hinv25 h64 (hG.rem hrem) h_v78 as ⟨v79, s26, hinv26, h_v79⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 dropping h_v78 hinv25 s25 v78
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v80, s27, hinv27, h_v80⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 h_v79 dropping hinv26 s26
      step as ⟨e_v81, he_v81⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v81 (by rw [he_v81]; rfl) h_v80 h_v26 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v81, s28, hinv28, h_v81⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 h_v79 dropping h_v80 he_v81 hinv27 e_v81 s27 v80
      store_step with ih.eo__24str_5fflatten s28 v81 _ hinv28 h64 (hG.rem hrem) h_v81 as ⟨v82, s29, hinv29, h_v82⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 h_v79 dropping h_v81 hinv28 s28 v81
      store_step with ih.eo__24str_5foverlap_5frec s29 v79 v82 _ _ hinv29 h64 (hG.rem hrem) h_v79 h_v82 as ⟨v83, s30, hinv30, h_v83⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v76 dropping h_v79 h_v82 hinv29 s29 v79 v82
      step as ⟨e_v84, he_v84⟩
      store_step with Store.builtin_spec_gt s30 e_v84 (by rw [he_v84]; rfl) h_v76 h_v83 hinv30 h64 as ⟨v84, s31, hinv31, h_v84⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 dropping h_v76 h_v83 he_v84 hinv30 e_v84 s30 v76 v83
      store_step with Store.literal_boolean_spec s31 false hinv31 h64 as ⟨v85, s32, hinv32, h_v85⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v84 dropping hinv31 s31
      have h_req_v114 := (show requires_2_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s32 v84 v85 v19 v26 v33 v30 v9 ⦃ r s' => s'.Inv ∧ s32.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_2_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s32
        req_same v84 v85 with h_v84 h_v85 using hinv32 hG
        req_stuck h_v84 as hq_v84 using hinv32 hG
        store_step with CtorSpec.eo__3d.constant s32 hinv32 h64 as ⟨v86, s33, hinv33, h_v86⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 dropping h_v84 h_v85 hinv32 s32 v84 v85
        store_step with CtorSpec.eo_str_2econtains.constant s33 hinv33 h64 as ⟨v87, s34, hinv34, h_v87⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v86 dropping hinv33 s33
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v86 h_v87 dropping hinv34 s34
        store_step with Store.apply_rep s35 v88 v19 _ _ hinv35 h64 h_v88 h_v19 (by ns_tac) (by ns_tac) as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v86 h_v87 dropping h_v88 hinv35 s35 v88
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s36 hinv36 h64 as ⟨v90, s37, hinv37, h_v90⟩ growing hG carrying h_v9 h_v19 h_v26 h_v30 h_v33 h_v86 h_v87 h_v89 dropping hinv36 s36
        store_step with Store.apply_rep s37 v90 v26 _ _ hinv37 h64 h_v90 h_v26 (by ns_tac) (by ns_tac) as ⟨v91, s38, hinv38, h_v91⟩ growing hG carrying h_v9 h_v19 h_v30 h_v33 h_v86 h_v87 h_v89 dropping h_v26 h_v90 hinv37 s37 v26 v90
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v92, s39, hinv39, h_v92⟩ growing hG carrying h_v9 h_v19 h_v30 h_v33 h_v86 h_v87 h_v89 h_v91 dropping hinv38 s38
        store_step with Store.apply_rep s39 v92 v33 _ _ hinv39 h64 h_v92 h_v33 (by ns_tac) (by ns_tac) as ⟨v93, s40, hinv40, h_v93⟩ growing hG carrying h_v9 h_v19 h_v30 h_v33 h_v86 h_v87 h_v89 h_v91 dropping h_v92 hinv39 s39 v92
        store_step with Store.apply_rep s40 v93 v30 _ _ hinv40 h64 h_v93 h_v30 (by ns_tac) (by ns_tac) as ⟨v94, s41, hinv41, h_v94⟩ growing hG carrying h_v9 h_v19 h_v33 h_v86 h_v87 h_v89 h_v91 dropping h_v30 h_v93 hinv40 s40 v30 v93
        store_step with Store.apply_rep s41 v91 v94 _ _ hinv41 h64 h_v91 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s42, hinv42, h_v95⟩ growing hG carrying h_v9 h_v19 h_v33 h_v86 h_v87 h_v89 dropping h_v91 h_v94 hinv41 s41 v91 v94
        store_step with Store.apply_rep s42 v89 v95 _ _ hinv42 h64 h_v89 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s43, hinv43, h_v96⟩ growing hG carrying h_v9 h_v19 h_v33 h_v86 h_v87 dropping h_v89 h_v95 hinv42 s42 v89 v95
        store_step with Store.apply_rep s43 v87 v96 _ _ hinv43 h64 h_v87 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s44, hinv44, h_v97⟩ growing hG carrying h_v9 h_v19 h_v33 h_v86 dropping h_v87 h_v96 hinv43 s43 v87 v96
        store_step with Store.apply_rep s44 v97 v9 _ _ hinv44 h64 h_v97 h_v9 (by ns_tac) (by ns_tac) as ⟨v98, s45, hinv45, h_v98⟩ growing hG carrying h_v9 h_v19 h_v33 h_v86 dropping h_v97 hinv44 s44 v97
        store_step with Store.apply_rep s45 v86 v98 _ _ hinv45 h64 h_v86 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s46, hinv46, h_v99⟩ growing hG carrying h_v9 h_v19 h_v33 dropping h_v86 h_v98 hinv45 s45 v86 v98
        store_step with CtorSpec.eo_or.constant s46 hinv46 h64 as ⟨v100, s47, hinv47, h_v100⟩ growing hG carrying h_v9 h_v19 h_v33 h_v99 dropping hinv46 s46
        store_step with CtorSpec.eo_str_2econtains.constant s47 hinv47 h64 as ⟨v101, s48, hinv48, h_v101⟩ growing hG carrying h_v9 h_v19 h_v33 h_v99 h_v100 dropping hinv47 s47
        store_step with Store.apply_rep s48 v101 v19 _ _ hinv48 h64 h_v101 h_v19 (by ns_tac) (by ns_tac) as ⟨v102, s49, hinv49, h_v102⟩ growing hG carrying h_v9 h_v33 h_v99 h_v100 dropping h_v101 h_v19 hinv48 s48 v101 v19
        store_step with Store.apply_rep s49 v102 v9 _ _ hinv49 h64 h_v102 h_v9 (by ns_tac) (by ns_tac) as ⟨v103, s50, hinv50, h_v103⟩ growing hG carrying h_v9 h_v33 h_v99 h_v100 dropping h_v102 hinv49 s49 v102
        store_step with Store.apply_rep s50 v100 v103 _ _ hinv50 h64 h_v100 h_v103 (by ns_tac) (by ns_tac) as ⟨v104, s51, hinv51, h_v104⟩ growing hG carrying h_v9 h_v33 h_v99 dropping h_v100 h_v103 hinv50 s50 v100 v103
        store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v105, s52, hinv52, h_v105⟩ growing hG carrying h_v9 h_v33 h_v99 h_v104 dropping hinv51 s51
        store_step with CtorSpec.eo_str_2econtains.constant s52 hinv52 h64 as ⟨v106, s53, hinv53, h_v106⟩ growing hG carrying h_v9 h_v33 h_v99 h_v104 h_v105 dropping hinv52 s52
        store_step with Store.apply_rep s53 v106 v33 _ _ hinv53 h64 h_v106 h_v33 (by ns_tac) (by ns_tac) as ⟨v107, s54, hinv54, h_v107⟩ growing hG carrying h_v9 h_v99 h_v104 h_v105 dropping h_v106 h_v33 hinv53 s53 v106 v33
        store_step with Store.apply_rep s54 v107 v9 _ _ hinv54 h64 h_v107 h_v9 (by ns_tac) (by ns_tac) as ⟨v108, s55, hinv55, h_v108⟩ growing hG carrying h_v99 h_v104 h_v105 dropping h_v107 h_v9 hinv54 s54 v107 v9
        store_step with Store.apply_rep s55 v105 v108 _ _ hinv55 h64 h_v105 h_v108 (by ns_tac) (by ns_tac) as ⟨v109, s56, hinv56, h_v109⟩ growing hG carrying h_v99 h_v104 dropping h_v105 h_v108 hinv55 s55 v105 v108
        store_step with Store.literal_boolean_spec s56 false hinv56 h64 as ⟨v110, s57, hinv57, h_v110⟩ growing hG carrying h_v99 h_v104 h_v109 dropping hinv56 s56
        store_step with Store.apply_rep s57 v109 v110 _ _ hinv57 h64 h_v109 h_v110 (by ns_tac) (by ns_tac) as ⟨v111, s58, hinv58, h_v111⟩ growing hG carrying h_v99 h_v104 dropping h_v109 h_v110 hinv57 s57 v109 v110
        store_step with Store.apply_rep s58 v104 v111 _ _ hinv58 h64 h_v104 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s59, hinv59, h_v112⟩ growing hG carrying h_v99 dropping h_v104 h_v111 hinv58 s58 v104 v111
        store_step with Store.apply_rep s59 v99 v112 _ _ hinv59 h64 h_v99 h_v112 (by ns_tac) (by ns_tac) as ⟨v113, s60, hinv60, h_v113⟩ growing hG carrying dropping h_v112 h_v99 hinv59 s59 v112 v99
        req_done hinv60 hG with h_v113 using hq_v84)
      store_step with h_req_v114 as ⟨v114, s61, hinv61, h_v114⟩ growing hG carrying dropping h_req_v114 h_v19 h_v26 h_v30 h_v33 h_v84 h_v85 h_v9 hinv32 s32 v19 v26 v30 v33 v84 v85 v9
      req_done hinv61 hG with h_v114 using hq_v74)
    store_step with h_req_v115 as ⟨v115, s62, hinv62, h_v115⟩ growing hG carrying dropping h_req_v115 h_v19 h_v26 h_v30 h_v33 h_v74 h_v75 h_v9 hinv22 s22 v19 v26 v30 v33 v74 v75 v9
    req_done hinv62 hG with h_v115 using hq_v64)
  store_step with h_req_v116 as ⟨v116, s63, hinv63, h_v116⟩ growing hG carrying dropping h_req_v116 h_v19 h_v26 h_v30 h_v33 h_v64 h_v65 h_v9 hinv12 s12 v19 v26 v30 v33 v64 v65 v9
  case_done hinv63 hG with h_v116 in EoCases.__eo_prog_str_overlap_split_ctn.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23 hn_v25 hn_v26 hn_v29 hn_v30 hn_v32 hn_v33 hn_v36 hn_v37 hn_v39 hn_v40 hn_v43 hn_v44 hn_v46 hn_v47 hn_v50 hn_v51 hn_v53 hn_v54 hn_v57 hn_v58 hn_v60 hn_v61

/-- logos's `__eo_prog_str_overlap_split_ctn` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_overlap_split_ctn x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_overlap_split_ctn.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_overlap_split_ctn
  unfold EoCases.__eo_prog_str_overlap_split_ctn.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_overlap_split_ctn x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_overlap_split_ctn.case_0

theorem eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_overlap_split_ctn x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
