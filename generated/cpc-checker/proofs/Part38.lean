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

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_same v11 a3 with h_v11 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 h_v20 h_v21 dropping h_a5 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_same v28 a2 with h_v28 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  pat_same v25 a3 with h_v25 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 dropping h_v25 h_v27 h_v28 h_v29 hinv5 s5 v25 v27 v28 v29
  pat_same v18 v30 with h_v18 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v18 h_v30 hinv6 s6 v18 v30
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2ereplace.constant s8 hinv8 h64 as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping hinv8 s8
  store_step with Store.apply_rep s9 v33 a0 _ _ hinv9 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s10, hinv10, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v33 hinv9 s9 v33
  store_step with Store.apply_rep s10 v34 a1 _ _ hinv10 h64 h_v34 h_a1 (by ns_tac) (by ns_tac) as ⟨v35, s11, hinv11, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v34 hinv10 s10 v34
  store_step with Store.apply_rep s11 v35 a2 _ _ hinv11 h64 h_v35 h_a2 (by ns_tac) (by ns_tac) as ⟨v36, s12, hinv12, h_v36⟩ growing hG carrying h_a0 h_a1 h_a3 h_v31 h_v32 dropping h_a2 h_v35 hinv11 s11 v35
  store_step with Store.apply_rep s12 v32 v36 _ _ hinv12 h64 h_v32 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s13, hinv13, h_v37⟩ growing hG carrying h_a0 h_a1 h_a3 h_v31 dropping h_v32 h_v36 hinv12 s12 v32 v36
  store_step with Store.apply_rep s13 v37 a3 _ _ hinv13 h64 h_v37 h_a3 (by ns_tac) (by ns_tac) as ⟨v38, s14, hinv14, h_v38⟩ growing hG carrying h_a0 h_a1 h_a3 h_v31 dropping h_v37 hinv13 s13 v37
  store_step with Store.apply_rep s14 v31 v38 _ _ hinv14 h64 h_v31 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s15, hinv15, h_v39⟩ growing hG carrying h_a0 h_a1 h_a3 dropping h_v31 h_v38 hinv14 s14 v31 v38
  store_step with CtorSpec.eo_and.constant s15 hinv15 h64 as ⟨v40, s16, hinv16, h_v40⟩ growing hG carrying h_a0 h_a1 h_a3 h_v39 dropping hinv15 s15
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v41, s17, hinv17, h_v41⟩ growing hG carrying h_a0 h_a1 h_a3 h_v39 h_v40 dropping hinv16 s16
  store_step with Store.apply_rep s17 v41 a0 _ _ hinv17 h64 h_v41 h_a0 (by ns_tac) (by ns_tac) as ⟨v42, s18, hinv18, h_v42⟩ growing hG carrying h_a1 h_a3 h_v39 h_v40 dropping h_a0 h_v41 hinv17 s17 v41
  store_step with Store.apply_rep s18 v42 a3 _ _ hinv18 h64 h_v42 h_a3 (by ns_tac) (by ns_tac) as ⟨v43, s19, hinv19, h_v43⟩ growing hG carrying h_a1 h_a3 h_v39 h_v40 dropping h_v42 hinv18 s18 v42
  store_step with Store.apply_rep s19 v40 v43 _ _ hinv19 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s20, hinv20, h_v44⟩ growing hG carrying h_a1 h_a3 h_v39 dropping h_v40 h_v43 hinv19 s19 v40 v43
  store_step with CtorSpec.eo_and.constant s20 hinv20 h64 as ⟨v45, s21, hinv21, h_v45⟩ growing hG carrying h_a1 h_a3 h_v39 h_v44 dropping hinv20 s20
  store_step with CtorSpec.eo_not.constant s21 hinv21 h64 as ⟨v46, s22, hinv22, h_v46⟩ growing hG carrying h_a1 h_a3 h_v39 h_v44 h_v45 dropping hinv21 s21
  store_step with CtorSpec.eo__3d.constant s22 hinv22 h64 as ⟨v47, s23, hinv23, h_v47⟩ growing hG carrying h_a1 h_a3 h_v39 h_v44 h_v45 h_v46 dropping hinv22 s22
  store_step with Store.apply_rep s23 v47 a1 _ _ hinv23 h64 h_v47 h_a1 (by ns_tac) (by ns_tac) as ⟨v48, s24, hinv24, h_v48⟩ growing hG carrying h_a3 h_v39 h_v44 h_v45 h_v46 dropping h_a1 h_v47 hinv23 s23 v47
  store_step with Store.apply_rep s24 v48 a3 _ _ hinv24 h64 h_v48 h_a3 (by ns_tac) (by ns_tac) as ⟨v49, s25, hinv25, h_v49⟩ growing hG carrying h_v39 h_v44 h_v45 h_v46 dropping h_a3 h_v48 hinv24 s24 v48
  store_step with Store.apply_rep s25 v46 v49 _ _ hinv25 h64 h_v46 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s26, hinv26, h_v50⟩ growing hG carrying h_v39 h_v44 h_v45 dropping h_v46 h_v49 hinv25 s25 v46 v49
  store_step with Store.apply_rep s26 v45 v50 _ _ hinv26 h64 h_v45 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s27, hinv27, h_v51⟩ growing hG carrying h_v39 h_v44 dropping h_v45 h_v50 hinv26 s26 v45 v50
  store_step with Store.literal_boolean_spec s27 true hinv27 h64 as ⟨v52, s28, hinv28, h_v52⟩ growing hG carrying h_v39 h_v44 h_v51 dropping hinv27 s27
  store_step with Store.apply_rep s28 v51 v52 _ _ hinv28 h64 h_v51 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s29, hinv29, h_v53⟩ growing hG carrying h_v39 h_v44 dropping h_v51 h_v52 hinv28 s28 v51 v52
  store_step with Store.apply_rep s29 v44 v53 _ _ hinv29 h64 h_v44 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s30, hinv30, h_v54⟩ growing hG carrying h_v39 dropping h_v44 h_v53 hinv29 s29 v44 v53
  store_step with Store.apply_rep s30 v39 v54 _ _ hinv30 h64 h_v39 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s31, hinv31, h_v55⟩ growing hG carrying dropping h_v39 h_v54 hinv30 s30 v39 v54
  case_done hinv31 hG with h_v55 in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28

/-- logos's `__eo_prog_str_eq_repl_emp_tgt_nemp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_eq_repl_emp_tgt_nemp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_emp_tgt_nemp
  unfold EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_emp_tgt_nemp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_eq_repl_emp_tgt_nemp.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_emp_tgt_nemp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v20 h_v21 dropping h_a4 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 hinv4 s4 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  pat_same v25 a1 with h_v25 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v27, s6, hinv6, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 dropping h_v24 h_v25 h_v26 hinv5 s5 v24 v25 v26
  pat_same v18 v27 with h_v18 h_v27 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v28, s7, hinv7, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v18 h_v27 hinv6 s6 v18 v27
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v29, s8, hinv8, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2ereplace.constant s8 hinv8 h64 as ⟨v30, s9, hinv9, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v29 dropping hinv8 s8
  store_step with Store.apply_rep s9 v30 a0 _ _ hinv9 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s10, hinv10, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v29 dropping h_v30 hinv9 s9 v30
  store_step with Store.apply_rep s10 v31 a1 _ _ hinv10 h64 h_v31 h_a1 (by ns_tac) (by ns_tac) as ⟨v32, s11, hinv11, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v29 dropping h_v31 hinv10 s10 v31
  store_step with Store.apply_rep s11 v32 a2 _ _ hinv11 h64 h_v32 h_a2 (by ns_tac) (by ns_tac) as ⟨v33, s12, hinv12, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v29 dropping h_v32 hinv11 s11 v32
  store_step with Store.apply_rep s12 v29 v33 _ _ hinv12 h64 h_v29 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s13, hinv13, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 dropping h_v29 h_v33 hinv12 s12 v29 v33
  store_step with Store.apply_rep s13 v34 a2 _ _ hinv13 h64 h_v34 h_a2 (by ns_tac) (by ns_tac) as ⟨v35, s14, hinv14, h_v35⟩ growing hG carrying h_a0 h_a1 h_v28 dropping h_a2 h_v34 hinv13 s13 v34
  store_step with Store.apply_rep s14 v28 v35 _ _ hinv14 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s15, hinv15, h_v36⟩ growing hG carrying h_a0 h_a1 dropping h_v28 h_v35 hinv14 s14 v28 v35
  store_step with CtorSpec.eo_str_2eprefixof.constant s15 hinv15 h64 as ⟨v37, s16, hinv16, h_v37⟩ growing hG carrying h_a0 h_a1 h_v36 dropping hinv15 s15
  store_step with Store.apply_rep s16 v37 a0 _ _ hinv16 h64 h_v37 h_a0 (by ns_tac) (by ns_tac) as ⟨v38, s17, hinv17, h_v38⟩ growing hG carrying h_a1 h_v36 dropping h_a0 h_v37 hinv16 s16 v37
  store_step with Store.apply_rep s17 v38 a1 _ _ hinv17 h64 h_v38 h_a1 (by ns_tac) (by ns_tac) as ⟨v39, s18, hinv18, h_v39⟩ growing hG carrying h_v36 dropping h_a1 h_v38 hinv17 s17 v38
  store_step with Store.apply_rep s18 v36 v39 _ _ hinv18 h64 h_v36 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s19, hinv19, h_v40⟩ growing hG carrying dropping h_v36 h_v39 hinv18 s18 v36 v39
  case_done hinv19 hG with h_v40 in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25

/-- logos's `__eo_prog_str_eq_repl_len_one_emp_prefix` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_eq_repl_len_one_emp_prefix x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_len_one_emp_prefix
  unfold EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_len_one_emp_prefix x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_eq_repl_len_one_emp_prefix.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_len_one_emp_prefix x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_same v11 a3 with h_v11 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 h_v20 h_v21 dropping h_a5 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_same v28 a2 with h_v28 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  pat_same v25 a3 with h_v25 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v18 dropping h_v25 h_v27 h_v28 h_v29 hinv5 s5 v25 v27 v28 v29
  pat_same v18 v30 with h_v18 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v18 h_v30 hinv6 s6 v18 v30
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2ereplace.constant s8 hinv8 h64 as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping hinv8 s8
  store_step with Store.apply_rep s9 v33 a3 _ _ hinv9 h64 h_v33 h_a3 (by ns_tac) (by ns_tac) as ⟨v34, s10, hinv10, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v33 hinv9 s9 v33
  store_step with Store.apply_rep s10 v34 a0 _ _ hinv10 h64 h_v34 h_a0 (by ns_tac) (by ns_tac) as ⟨v35, s11, hinv11, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v34 hinv10 s10 v34
  store_step with Store.apply_rep s11 v35 a1 _ _ hinv11 h64 h_v35 h_a1 (by ns_tac) (by ns_tac) as ⟨v36, s12, hinv12, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v35 hinv11 s11 v35
  store_step with Store.apply_rep s12 v32 v36 _ _ hinv12 h64 h_v32 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s13, hinv13, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping h_v32 h_v36 hinv12 s12 v32 v36
  store_step with Store.apply_rep s13 v37 a2 _ _ hinv13 h64 h_v37 h_a2 (by ns_tac) (by ns_tac) as ⟨v38, s14, hinv14, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping h_v37 hinv13 s13 v37
  store_step with Store.apply_rep s14 v31 v38 _ _ hinv14 h64 h_v31 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s15, hinv15, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v31 h_v38 hinv14 s14 v31 v38
  store_step with CtorSpec.eo_and.constant s15 hinv15 h64 as ⟨v40, s16, hinv16, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v39 dropping hinv15 s15
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v41, s17, hinv17, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v39 h_v40 dropping hinv16 s16
  store_step with Store.apply_rep s17 v41 a0 _ _ hinv17 h64 h_v41 h_a0 (by ns_tac) (by ns_tac) as ⟨v42, s18, hinv18, h_v42⟩ growing hG carrying h_a1 h_a2 h_a3 h_v39 h_v40 dropping h_a0 h_v41 hinv17 s17 v41
  store_step with Store.apply_rep s18 v42 a3 _ _ hinv18 h64 h_v42 h_a3 (by ns_tac) (by ns_tac) as ⟨v43, s19, hinv19, h_v43⟩ growing hG carrying h_a1 h_a2 h_v39 h_v40 dropping h_a3 h_v42 hinv18 s18 v42
  store_step with Store.apply_rep s19 v40 v43 _ _ hinv19 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s20, hinv20, h_v44⟩ growing hG carrying h_a1 h_a2 h_v39 dropping h_v40 h_v43 hinv19 s19 v40 v43
  store_step with CtorSpec.eo_and.constant s20 hinv20 h64 as ⟨v45, s21, hinv21, h_v45⟩ growing hG carrying h_a1 h_a2 h_v39 h_v44 dropping hinv20 s20
  store_step with CtorSpec.eo__3d.constant s21 hinv21 h64 as ⟨v46, s22, hinv22, h_v46⟩ growing hG carrying h_a1 h_a2 h_v39 h_v44 h_v45 dropping hinv21 s21
  store_step with Store.apply_rep s22 v46 a1 _ _ hinv22 h64 h_v46 h_a1 (by ns_tac) (by ns_tac) as ⟨v47, s23, hinv23, h_v47⟩ growing hG carrying h_a2 h_v39 h_v44 h_v45 dropping h_a1 h_v46 hinv22 s22 v46
  store_step with Store.apply_rep s23 v47 a2 _ _ hinv23 h64 h_v47 h_a2 (by ns_tac) (by ns_tac) as ⟨v48, s24, hinv24, h_v48⟩ growing hG carrying h_v39 h_v44 h_v45 dropping h_a2 h_v47 hinv23 s23 v47
  store_step with Store.apply_rep s24 v45 v48 _ _ hinv24 h64 h_v45 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s25, hinv25, h_v49⟩ growing hG carrying h_v39 h_v44 dropping h_v45 h_v48 hinv24 s24 v45 v48
  store_step with Store.literal_boolean_spec s25 true hinv25 h64 as ⟨v50, s26, hinv26, h_v50⟩ growing hG carrying h_v39 h_v44 h_v49 dropping hinv25 s25
  store_step with Store.apply_rep s26 v49 v50 _ _ hinv26 h64 h_v49 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s27, hinv27, h_v51⟩ growing hG carrying h_v39 h_v44 dropping h_v49 h_v50 hinv26 s26 v49 v50
  store_step with Store.apply_rep s27 v44 v51 _ _ hinv27 h64 h_v44 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s28, hinv28, h_v52⟩ growing hG carrying h_v39 dropping h_v44 h_v51 hinv27 s27 v44 v51
  store_step with Store.apply_rep s28 v39 v52 _ _ hinv28 h64 h_v39 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s29, hinv29, h_v53⟩ growing hG carrying dropping h_v39 h_v52 hinv28 s28 v39 v52
  case_done hinv29 hG with h_v53 in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28

/-- logos's `__eo_prog_str_eq_repl_nemp_src_emp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_eq_repl_nemp_src_emp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_nemp_src_emp
  unfold EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_nemp_src_emp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_eq_repl_nemp_src_emp.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_nemp_src_emp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_no_change.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_no_change.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v4 v16 with h_v4 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_no_change.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v16 h_v4 hinv3 s3 v16 v4
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2ereplace.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a2 _ _ hinv8 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 dropping h_a2 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_a1 h_v17 dropping h_v18 h_v22 hinv9 s9 v18 v22
  store_step with Store.apply_rep s10 v23 a0 _ _ hinv10 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a0 h_a1 h_v17 dropping h_v23 hinv10 s10 v23
  store_step with Store.apply_rep s11 v17 v24 _ _ hinv11 h64 h_v17 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a0 h_a1 dropping h_v17 h_v24 hinv11 s11 v17 v24
  store_step with CtorSpec.eo_not.constant s12 hinv12 h64 as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_a0 h_a1 h_v25 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2econtains.constant s13 hinv13 h64 as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying h_a0 h_a1 h_v25 h_v26 dropping hinv13 s13
  store_step with Store.apply_rep s14 v27 a0 _ _ hinv14 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s15, hinv15, h_v28⟩ growing hG carrying h_a1 h_v25 h_v26 dropping h_a0 h_v27 hinv14 s14 v27
  store_step with Store.apply_rep s15 v28 a1 _ _ hinv15 h64 h_v28 h_a1 (by ns_tac) (by ns_tac) as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying h_v25 h_v26 dropping h_a1 h_v28 hinv15 s15 v28
  store_step with Store.apply_rep s16 v26 v29 _ _ hinv16 h64 h_v26 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s17, hinv17, h_v30⟩ growing hG carrying h_v25 dropping h_v26 h_v29 hinv16 s16 v26 v29
  store_step with Store.apply_rep s17 v25 v30 _ _ hinv17 h64 h_v25 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s18, hinv18, h_v31⟩ growing hG carrying dropping h_v25 h_v30 hinv17 s17 v25 v30
  case_done hinv18 hG with h_v31 in EoCases.__eo_prog_str_eq_repl_no_change.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- logos's `__eo_prog_str_eq_repl_no_change` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_eq_repl_no_change x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_no_change.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_no_change
  unfold EoCases.__eo_prog_str_eq_repl_no_change.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_no_change x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_eq_repl_no_change.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_no_change x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_self_emp.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_self_emp.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v13 h_v4 hinv3 s3 v13 v4
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2ereplace.constant s5 hinv5 h64 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 h_v15 dropping hinv5 s5
  store_step with Store.apply_rep s6 v16 a0 _ _ hinv6 h64 h_v16 h_a0 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 h_v15 dropping h_v16 hinv6 s6 v16
  store_step with Store.apply_rep s7 v17 a1 _ _ hinv7 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a2 h_v14 h_v15 dropping h_a1 h_v17 hinv7 s7 v17
  store_step with Store.apply_rep s8 v18 a0 _ _ hinv8 h64 h_v18 h_a0 (by ns_tac) (by ns_tac) as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a2 h_v14 h_v15 dropping h_v18 hinv8 s8 v18
  store_step with Store.apply_rep s9 v15 v19 _ _ hinv9 h64 h_v15 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a2 h_v14 dropping h_v15 h_v19 hinv9 s9 v15 v19
  store_step with Store.apply_rep s10 v20 a2 _ _ hinv10 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a2 h_v14 dropping h_v20 hinv10 s10 v20
  store_step with Store.apply_rep s11 v14 v21 _ _ hinv11 h64 h_v14 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a2 dropping h_v14 h_v21 hinv11 s11 v14 v21
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 h_a2 h_v22 dropping hinv12 s12
  store_step with Store.apply_rep s13 v23 a0 _ _ hinv13 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a2 h_v22 dropping h_a0 h_v23 hinv13 s13 v23
  store_step with Store.apply_rep s14 v24 a2 _ _ hinv14 h64 h_v24 h_a2 (by ns_tac) (by ns_tac) as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_v22 dropping h_a2 h_v24 hinv14 s14 v24
  store_step with Store.apply_rep s15 v22 v25 _ _ hinv15 h64 h_v22 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying dropping h_v22 h_v25 hinv15 s15 v22 v25
  case_done hinv16 hG with h_v26 in EoCases.__eo_prog_str_eq_repl_self_emp.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- logos's `__eo_prog_str_eq_repl_self_emp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_eq_repl_self_emp x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_self_emp.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_self_emp
  unfold EoCases.__eo_prog_str_eq_repl_self_emp.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_self_emp x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_eq_repl_self_emp.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_self_emp x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_self_src.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_self_src.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2ereplace.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a0 _ _ hinv5 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v1 v5 _ _ hinv6 h64 h_v1 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v5 hinv6 s6 v1 v5
  store_step with Store.apply_rep s7 v6 a1 _ _ hinv7 h64 h_v6 h_a1 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_v8 dropping h_a0 h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v8 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v8 v11 _ _ hinv12 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v8 hinv12 s12 v11 v8
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_str_eq_repl_self_src.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_eq_repl_self_src` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_eq_repl_self_src x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_self_src.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_self_src
  unfold EoCases.__eo_prog_str_eq_repl_self_src.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_self_src x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_eq_repl_self_src.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_self_src x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v14 h_v15 h_v16 hinv3 s3 v14 v15 v16
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2ereplace.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a2 _ _ hinv8 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v18 dropping h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping h_v18 h_v22 hinv9 s9 v18 v22
  store_step with Store.apply_rep s10 v23 a2 _ _ hinv10 h64 h_v23 h_a2 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping h_v23 hinv10 s10 v23
  store_step with Store.apply_rep s11 v17 v24 _ _ hinv11 h64 h_v17 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v17 h_v24 hinv11 s11 v17 v24
  store_step with CtorSpec.eo_or.constant s12 hinv12 h64 as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping hinv12 s12
  store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping hinv13 s13
  store_step with Store.apply_rep s14 v27 a0 _ _ hinv14 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s15, hinv15, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping h_v27 hinv14 s14 v27
  store_step with Store.apply_rep s15 v28 a1 _ _ hinv15 h64 h_v28 h_a1 (by ns_tac) (by ns_tac) as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying h_a0 h_a2 h_v25 h_v26 dropping h_a1 h_v28 hinv15 s15 v28
  store_step with Store.apply_rep s16 v26 v29 _ _ hinv16 h64 h_v26 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s17, hinv17, h_v30⟩ growing hG carrying h_a0 h_a2 h_v25 dropping h_v26 h_v29 hinv16 s16 v26 v29
  store_step with CtorSpec.eo_or.constant s17 hinv17 h64 as ⟨v31, s18, hinv18, h_v31⟩ growing hG carrying h_a0 h_a2 h_v25 h_v30 dropping hinv17 s17
  store_step with CtorSpec.eo__3d.constant s18 hinv18 h64 as ⟨v32, s19, hinv19, h_v32⟩ growing hG carrying h_a0 h_a2 h_v25 h_v30 h_v31 dropping hinv18 s18
  store_step with Store.apply_rep s19 v32 a0 _ _ hinv19 h64 h_v32 h_a0 (by ns_tac) (by ns_tac) as ⟨v33, s20, hinv20, h_v33⟩ growing hG carrying h_a2 h_v25 h_v30 h_v31 dropping h_a0 h_v32 hinv19 s19 v32
  store_step with Store.apply_rep s20 v33 a2 _ _ hinv20 h64 h_v33 h_a2 (by ns_tac) (by ns_tac) as ⟨v34, s21, hinv21, h_v34⟩ growing hG carrying h_v25 h_v30 h_v31 dropping h_a2 h_v33 hinv20 s20 v33
  store_step with Store.apply_rep s21 v31 v34 _ _ hinv21 h64 h_v31 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s22, hinv22, h_v35⟩ growing hG carrying h_v25 h_v30 dropping h_v31 h_v34 hinv21 s21 v31 v34
  store_step with Store.literal_boolean_spec s22 false hinv22 h64 as ⟨v36, s23, hinv23, h_v36⟩ growing hG carrying h_v25 h_v30 h_v35 dropping hinv22 s22
  store_step with Store.apply_rep s23 v35 v36 _ _ hinv23 h64 h_v35 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s24, hinv24, h_v37⟩ growing hG carrying h_v25 h_v30 dropping h_v35 h_v36 hinv23 s23 v35 v36
  store_step with Store.apply_rep s24 v30 v37 _ _ hinv24 h64 h_v30 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s25, hinv25, h_v38⟩ growing hG carrying h_v25 dropping h_v30 h_v37 hinv24 s24 v30 v37
  store_step with Store.apply_rep s25 v25 v38 _ _ hinv25 h64 h_v25 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s26, hinv26, h_v39⟩ growing hG carrying dropping h_v25 h_v38 hinv25 s25 v25 v38
  case_done hinv26 hG with h_v39 in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15

/-- logos's `__eo_prog_str_eq_repl_tgt_eq_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_eq_repl_tgt_eq_len x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_eq_repl_tgt_eq_len
  unfold EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_eq_repl_tgt_eq_len x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_eq_repl_tgt_eq_len.case_0

theorem eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_eq_repl_tgt_eq_len x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a3 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a3 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a3 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a3 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_v22 h_v24 h_v25 dropping h_a3 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  store_step with CtorSpec.eo_str_2eto_5fint.constant s5 hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_v22 h_v28 h_v29 dropping h_v24 h_v25 h_v26 hinv5 s5 v24 v25 v26
  pat_same v28 v30 with h_v28 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  pat_same v29 a1 with h_v29 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by rfl) hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_v22 dropping h_v28 h_v29 h_v30 hinv6 s6 v28 v29 v30
  pat_same v22 v31 with h_v22 h_v31 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_a0 h_a1 dropping h_v22 h_v31 hinv7 s7 v22 v31
  store_step with CtorSpec.eo_str_2econtains.constant s8 hinv8 h64 as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_a0 h_a1 h_v32 dropping hinv8 s8
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s9 hinv9 h64 as ⟨v34, s10, hinv10, h_v34⟩ growing hG carrying h_a0 h_a1 h_v32 h_v33 dropping hinv9 s9
  store_step with Store.apply_rep s10 v34 a0 _ _ hinv10 h64 h_v34 h_a0 (by ns_tac) (by ns_tac) as ⟨v35, s11, hinv11, h_v35⟩ growing hG carrying h_a1 h_v32 h_v33 dropping h_a0 h_v34 hinv10 s10 v34
  store_step with Store.apply_rep s11 v33 v35 _ _ hinv11 h64 h_v33 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s12, hinv12, h_v36⟩ growing hG carrying h_a1 h_v32 dropping h_v33 h_v35 hinv11 s11 v33 v35
  store_step with Store.apply_rep s12 v36 a1 _ _ hinv12 h64 h_v36 h_a1 (by ns_tac) (by ns_tac) as ⟨v37, s13, hinv13, h_v37⟩ growing hG carrying h_v32 dropping h_a1 h_v36 hinv12 s12 v36
  store_step with Store.apply_rep s13 v32 v37 _ _ hinv13 h64 h_v32 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s14, hinv14, h_v38⟩ growing hG carrying dropping h_v32 h_v37 hinv13 s13 v32 v37
  store_step with Store.literal_boolean_spec s14 false hinv14 h64 as ⟨v39, s15, hinv15, h_v39⟩ growing hG carrying h_v38 dropping hinv14 s14
  store_step with Store.apply_rep s15 v38 v39 _ _ hinv15 h64 h_v38 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s16, hinv16, h_v40⟩ growing hG carrying dropping h_v38 h_v39 hinv15 s15 v38 v39
  case_done hinv16 hG with h_v40 in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29

/-- logos's `__eo_prog_str_from_int_no_ctn_nondigit` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_from_int_no_ctn_nondigit x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_from_int_no_ctn_nondigit
  unfold EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_from_int_no_ctn_nondigit x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_from_int_no_ctn_nondigit.case_0

theorem eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_from_int_no_ctn_nondigit x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_concat_star_char.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_concat_star_char.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  pat_unapply h_v9 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s3 hinv3 h64 as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_v2 h_v16 h_v19 h_v22 h_v23 dropping h_v18 h_v20 h_v9 hinv3 s3 v18 v20 v9
  pat_same v22 v24 with h_v22 h_v24 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  store_step with ih.eo__24str_5ffixed_5flen_5fre s4 v23 _ hinv4 h64 (hG.rem hrem) h_v23 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 dropping h_v22 h_v24 hinv4 s4 v22 v24
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 h_v25 dropping hinv5 s5
  have h_req_v45 := (show requires_1_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar s6 v25 v26 v19 v16 v23 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    req_same v25 v26 with h_v25 h_v26 using hinv6 hG
    req_stuck h_v25 as hq_v25 using hinv6 hG
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 dropping h_v25 h_v26 hinv6 s6 v25 v26
    store_step with Store.apply_rep s7 v27 v19 _ _ hinv7 h64 h_v27 h_v19 (by ns_tac) (by ns_tac) as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 dropping h_v27 hinv7 s7 v27
    store_step with Store.apply_rep s8 v28 v16 _ _ hinv8 h64 h_v28 h_v16 (by ns_tac) (by ns_tac) as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 dropping h_v28 hinv8 s8 v28
    store_step with CtorSpec.eo_re_2e_2a.constant s9 hinv9 h64 as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 h_v29 dropping hinv9 s9
    store_step with Store.apply_rep s10 v30 v23 _ _ hinv10 h64 h_v30 h_v23 (by ns_tac) (by ns_tac) as ⟨v31, s11, hinv11, h_v31⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 h_v29 dropping h_v30 hinv10 s10 v30
    store_step with ih.eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s11 v29 v31 _ _ hinv11 h64 (hG.rem hrem) h_v29 h_v31 as ⟨v32, s12, hinv12, h_v32⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 dropping h_v29 h_v31 hinv11 s11 v29 v31
    have h_req_v44 := (show requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar s12 v32 v2 v19 v16 v23 ⦃ r s' => s'.Inv ∧ s12.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s12
      req_same v32 v2 with h_v32 h_v2 using hinv12 hG
      req_stuck h_v32 as hq_v32 using hinv12 hG
      store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v33, s13, hinv13, h_v33⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 dropping h_v32 hinv12 s12 v32
      store_step with CtorSpec.eo_str_2ein_5fre.constant s13 hinv13 h64 as ⟨v34, s14, hinv14, h_v34⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 h_v33 dropping hinv13 s13
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v35, s15, hinv15, h_v35⟩ growing hG carrying h_v2 h_v16 h_v19 h_v23 h_v33 h_v34 dropping hinv14 s14
      store_step with Store.apply_rep s15 v35 v19 _ _ hinv15 h64 h_v35 h_v19 (by ns_tac) (by ns_tac) as ⟨v36, s16, hinv16, h_v36⟩ growing hG carrying h_v2 h_v16 h_v23 h_v33 h_v34 dropping h_v19 h_v35 hinv15 s15 v19 v35
      store_step with Store.apply_rep s16 v36 v16 _ _ hinv16 h64 h_v36 h_v16 (by ns_tac) (by ns_tac) as ⟨v37, s17, hinv17, h_v37⟩ growing hG carrying h_v2 h_v23 h_v33 h_v34 dropping h_v16 h_v36 hinv16 s16 v16 v36
      store_step with Store.apply_rep s17 v34 v37 _ _ hinv17 h64 h_v34 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s18, hinv18, h_v38⟩ growing hG carrying h_v2 h_v23 h_v33 dropping h_v34 h_v37 hinv17 s17 v34 v37
      store_step with CtorSpec.eo_re_2e_2a.constant s18 hinv18 h64 as ⟨v39, s19, hinv19, h_v39⟩ growing hG carrying h_v2 h_v23 h_v33 h_v38 dropping hinv18 s18
      store_step with Store.apply_rep s19 v39 v23 _ _ hinv19 h64 h_v39 h_v23 (by ns_tac) (by ns_tac) as ⟨v40, s20, hinv20, h_v40⟩ growing hG carrying h_v2 h_v33 h_v38 dropping h_v23 h_v39 hinv19 s19 v23 v39
      store_step with Store.apply_rep s20 v38 v40 _ _ hinv20 h64 h_v38 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s21, hinv21, h_v41⟩ growing hG carrying h_v2 h_v33 dropping h_v38 h_v40 hinv20 s20 v38 v40
      store_step with Store.apply_rep s21 v33 v41 _ _ hinv21 h64 h_v33 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s22, hinv22, h_v42⟩ growing hG carrying h_v2 dropping h_v33 h_v41 hinv21 s21 v33 v41
      store_step with Store.apply_rep s22 v42 v2 _ _ hinv22 h64 h_v42 h_v2 (by ns_tac) (by ns_tac) as ⟨v43, s23, hinv23, h_v43⟩ growing hG carrying dropping h_v2 h_v42 hinv22 s22 v2 v42
      req_done hinv23 hG with h_v43 using hq_v32)
    store_step with h_req_v44 as ⟨v44, s24, hinv24, h_v44⟩ growing hG carrying dropping h_req_v44 h_v16 h_v19 h_v2 h_v23 h_v32 hinv12 s12 v16 v19 v2 v23 v32
    req_done hinv24 hG with h_v44 using hq_v25)
  store_step with h_req_v45 as ⟨v45, s25, hinv25, h_v45⟩ growing hG carrying dropping h_req_v45 h_v16 h_v19 h_v2 h_v23 h_v25 h_v26 hinv6 s6 v16 v19 v2 v23 v25 v26
  case_done hinv25 hG with h_v45 in EoCases.__eo_prog_str_in_re_concat_star_char.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23

/-- logos's `__eo_prog_str_in_re_concat_star_char` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_in_re_concat_star_char x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_concat_star_char.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_concat_star_char
  unfold EoCases.__eo_prog_str_in_re_concat_star_char.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_concat_star_char x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_concat_star_char.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_concat_star_char x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dconcat_2dstar_2dchar_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_consume.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_consume.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_in_re_consume.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_consume.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_consume.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_consume.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_consume.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_consume.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_consume.case_0
  store_step with ih.eo__24str_5fre_5fconsume s2 v12 v9 _ _ hinv2 h64 (hG.rem hrem) h_v12 h_v9 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  have h_req_v21 := (show requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume s3 v14 v2 v12 v9 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v14 v2 with h_v14 h_v2 using hinv3 hG
    req_stuck h_v14 as hq_v14 using hinv3 hG
    store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v14 hinv3 s3 v14
    store_step with CtorSpec.eo_str_2ein_5fre.constant s4 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping hinv4 s4
    store_step with Store.apply_rep s5 v16 v12 _ _ hinv5 h64 h_v16 h_v12 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v9 h_v15 dropping h_v12 h_v16 hinv5 s5 v12 v16
    store_step with Store.apply_rep s6 v17 v9 _ _ hinv6 h64 h_v17 h_v9 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v15 dropping h_v17 h_v9 hinv6 s6 v17 v9
    store_step with Store.apply_rep s7 v15 v18 _ _ hinv7 h64 h_v15 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v2 dropping h_v15 h_v18 hinv7 s7 v15 v18
    store_step with Store.apply_rep s8 v19 v2 _ _ hinv8 h64 h_v19 h_v2 (by ns_tac) (by ns_tac) as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v19 h_v2 hinv8 s8 v19 v2
    req_done hinv9 hG with h_v20 using hq_v14)
  store_step with h_req_v21 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying dropping h_req_v21 h_v12 h_v14 h_v2 h_v9 hinv3 s3 v12 v14 v2 v9
  case_done hinv10 hG with h_v21 in EoCases.__eo_prog_str_in_re_consume.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- logos's `__eo_prog_str_in_re_consume` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dconsume.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_in_re_consume x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_consume.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_consume
  unfold EoCases.__eo_prog_str_in_re_consume.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_consume x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dconsume.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_consume.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dconsume_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dconsume.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dconsume
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_consume x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dconsume_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_contains.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_contains.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with CtorSpec.eo_re_2e_2a.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_re_2eallchar.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v3 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v3 dropping h_v4 h_v5 hinv6 s6 v4 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 dropping hinv8 s8
  store_step with CtorSpec.eo_str_2eto_5fre.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v8 dropping h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v8 v10 _ _ hinv11 h64 h_v8 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 dropping h_v10 h_v8 hinv11 s11 v10 v8
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 dropping hinv12 s12
  store_step with CtorSpec.eo_re_2e_2a.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 h_v12 dropping hinv13 s13
  store_step with CtorSpec.eo_re_2eallchar.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 h_v12 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v13 v14 _ _ hinv15 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 h_v12 dropping h_v13 h_v14 hinv15 s15 v13 v14
  store_step with Store.apply_rep s16 v12 v15 _ _ hinv16 h64 h_v12 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 dropping h_v12 h_v15 hinv16 s16 v12 v15
  store_step with CtorSpec.eo_str_2eto_5fre.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 h_v16 dropping hinv17 s17
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s18 _ _ rfl hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 h_v16 h_v17 dropping hinv18 s18
  store_step with Store.apply_rep s19 v17 v18 _ _ hinv19 h64 h_v17 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 h_v16 dropping h_v17 h_v18 hinv19 s19 v17 v18
  store_step with Store.apply_rep s20 v16 v19 _ _ hinv20 h64 h_v16 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 h_v11 dropping h_v16 h_v19 hinv20 s20 v16 v19
  store_step with Store.apply_rep s21 v11 v20 _ _ hinv21 h64 h_v11 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v7 dropping h_v11 h_v20 hinv21 s21 v11 v20
  store_step with Store.apply_rep s22 v7 v21 _ _ hinv22 h64 h_v7 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v21 h_v7 hinv22 s22 v21 v7
  store_step with Store.apply_rep s23 v2 v22 _ _ hinv23 h64 h_v2 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v22 hinv23 s23 v2 v22
  store_step with Store.apply_rep s24 v0 v23 _ _ hinv24 h64 h_v0 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v23 hinv24 s24 v0 v23
  store_step with CtorSpec.eo_str_2econtains.constant s25 hinv25 h64 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_a0 h_a1 h_v24 dropping hinv25 s25
  store_step with Store.apply_rep s26 v25 a0 _ _ hinv26 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_a1 h_v24 dropping h_a0 h_v25 hinv26 s26 v25
  store_step with Store.apply_rep s27 v26 a1 _ _ hinv27 h64 h_v26 h_a1 (by ns_tac) (by ns_tac) as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_v24 dropping h_a1 h_v26 hinv27 s27 v26
  store_step with Store.apply_rep s28 v24 v27 _ _ hinv28 h64 h_v24 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying dropping h_v24 h_v27 hinv28 s28 v24 v27
  case_done hinv29 hG with h_v28 in EoCases.__eo_prog_str_in_re_contains.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_in_re_contains` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dcontains.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_in_re_contains x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_contains.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_contains
  unfold EoCases.__eo_prog_str_in_re_contains.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_contains x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dcontains.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_in_re_contains.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dcontains_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dcontains.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dcontains
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_contains x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dcontains_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2deval
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_in_re_eval.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_eval.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_eval.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_eval.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_eval.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_eval.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_eval.case_0
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_is_str s2 e_v14 (by rw [he_v14]; rfl) h_v12 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping hinv3 s3
  have h_req_v20 := (show requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2deval s4 v14 v15 v12 v9 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v14 v15 with h_v14 h_v15 using hinv4 hG
    req_stuck h_v14 as hq_v14 using hinv4 hG
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v14 h_v15 hinv4 s4 v14 v15
    step as ⟨e_v17, he_v17⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s5 e_v17 (by rw [he_v17]; rfl) h_v16 h_v12 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v16 he_v17 hinv5 e_v17 s5 v16
    store_step with ih.eo__24str_5fflatten s6 v17 _ hinv6 h64 (hG.rem hrem) h_v17 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v17 hinv6 s6 v17
    store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s7 v18 v9 _ _ hinv7 h64 (hG.rem hrem) h_v18 h_v9 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v18 hinv7 s7 v18
    req_done hinv8 hG with h_v19 using hq_v14)
  store_step with h_req_v20 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_req_v20 h_v14 h_v15 hinv4 s4 v14 v15
  have h_req_v27 := (show requires_1_eo__24eo_5fprog_5fstr_2din_2dre_2deval s9 v20 v2 v12 v9 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24eo_5fprog_5fstr_2din_2dre_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s9
    req_same v20 v2 with h_v20 h_v2 using hinv9 hG
    req_stuck h_v20 as hq_v20 using hinv9 hG
    store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v20 hinv9 s9 v20
    store_step with CtorSpec.eo_str_2ein_5fre.constant s10 hinv10 h64 as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying h_v2 h_v9 h_v12 h_v21 dropping hinv10 s10
    store_step with Store.apply_rep s11 v22 v12 _ _ hinv11 h64 h_v22 h_v12 (by ns_tac) (by ns_tac) as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying h_v2 h_v9 h_v21 dropping h_v12 h_v22 hinv11 s11 v12 v22
    store_step with Store.apply_rep s12 v23 v9 _ _ hinv12 h64 h_v23 h_v9 (by ns_tac) (by ns_tac) as ⟨v24, s13, hinv13, h_v24⟩ growing hG carrying h_v2 h_v21 dropping h_v23 h_v9 hinv12 s12 v23 v9
    store_step with Store.apply_rep s13 v21 v24 _ _ hinv13 h64 h_v21 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s14, hinv14, h_v25⟩ growing hG carrying h_v2 dropping h_v21 h_v24 hinv13 s13 v21 v24
    store_step with Store.apply_rep s14 v25 v2 _ _ hinv14 h64 h_v25 h_v2 (by ns_tac) (by ns_tac) as ⟨v26, s15, hinv15, h_v26⟩ growing hG carrying dropping h_v2 h_v25 hinv14 s14 v2 v25
    req_done hinv15 hG with h_v26 using hq_v20)
  store_step with h_req_v27 as ⟨v27, s16, hinv16, h_v27⟩ growing hG carrying dropping h_req_v27 h_v12 h_v2 h_v20 h_v9 hinv9 s9 v12 v2 v20 v9
  case_done hinv16 hG with h_v27 in EoCases.__eo_prog_str_in_re_eval.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- logos's `__eo_prog_str_in_re_eval` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2deval.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_in_re_eval x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_eval.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_eval
  unfold EoCases.__eo_prog_str_in_re_eval.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_eval x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2deval.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2deval
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2deval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_eval.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2deval_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2deval.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2deval
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2deval s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_eval x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2deval_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_from_int_dig_range.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_from_int_dig_range.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 h_v1 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with CtorSpec.eo_re_2e_2a.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v0 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_re_2erange.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v0 h_v4 h_v5 dropping hinv6 s6
  step as ⟨e_v7, he_v7⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s7 _ _ rfl hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v0 h_v4 h_v5 h_v6 dropping hinv7 s7
  replace h_v7 := Represents.rep_of_eq h_v7 (y := Eo.Term.String (SmtEval.native_string_lit "0")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v7]; decide)
  store_step with Store.apply_rep s8 v6 v7 _ _ hinv8 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v0 h_v4 h_v5 dropping h_v6 h_v7 he_v7 hinv8 e_v7 s8 v6 v7
  step as ⟨e_v9, he_v9⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s9 _ _ rfl hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v0 h_v4 h_v5 h_v8 dropping hinv9 s9
  replace h_v9 := Represents.rep_of_eq h_v9 (y := Eo.Term.String (SmtEval.native_string_lit "9")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v9]; decide)
  store_step with Store.apply_rep s10 v8 v9 _ _ hinv10 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v0 h_v4 h_v5 dropping h_v8 h_v9 he_v9 hinv10 e_v9 s10 v8 v9
  store_step with Store.apply_rep s11 v5 v10 _ _ hinv11 h64 h_v5 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v0 h_v4 dropping h_v10 h_v5 hinv11 s11 v10 v5
  store_step with Store.apply_rep s12 v4 v11 _ _ hinv12 h64 h_v4 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v0 dropping h_v11 h_v4 hinv12 s12 v11 v4
  store_step with Store.apply_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with Store.literal_boolean_spec s14 true hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v13 v14 _ _ hinv15 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv15 s15 v13 v14
  case_done hinv16 hG with h_v15 in EoCases.__eo_prog_str_in_re_from_int_dig_range.case_0 using hn_a0

/-- logos's `__eo_prog_str_in_re_from_int_dig_range` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_in_re_from_int_dig_range x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_from_int_dig_range.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_from_int_dig_range
  unfold EoCases.__eo_prog_str_in_re_from_int_dig_range.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_from_int_dig_range x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_from_int_dig_range.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_from_int_dig_range x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_v4 h_v6 h_v7 dropping h_a1 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  pat_same v14 a0 with h_v14 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 dropping h_v17 h_v4 hinv4 s4 v17 v4
  store_step with CtorSpec.eo_str_2ein_5fre.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_v18 dropping hinv5 s5
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s6 hinv6 h64 as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_v18 h_v19 dropping hinv6 s6
  store_step with Store.apply_rep s7 v20 a0 _ _ hinv7 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_v18 h_v19 dropping h_a0 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v19 v21 _ _ hinv8 h64 h_v19 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_v18 dropping h_v19 h_v21 hinv8 s8 v19 v21
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s9 hinv9 h64 as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_v18 h_v22 dropping hinv9 s9
  store_step with CtorSpec.eo_re_2erange.constant s10 hinv10 h64 as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_v18 h_v22 h_v23 dropping hinv10 s10
  step as ⟨e_v25, he_v25⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s11 _ _ rfl hinv11 h64 as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_v18 h_v22 h_v23 h_v24 dropping hinv11 s11
  replace h_v25 := Represents.rep_of_eq h_v25 (y := Eo.Term.String (SmtEval.native_string_lit "0")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v25]; decide)
  store_step with Store.apply_rep s12 v24 v25 _ _ hinv12 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_v18 h_v22 h_v23 dropping h_v24 h_v25 he_v25 hinv12 e_v25 s12 v24 v25
  step as ⟨e_v27, he_v27⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s13 _ _ rfl hinv13 h64 as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying h_v18 h_v22 h_v23 h_v26 dropping hinv13 s13
  replace h_v27 := Represents.rep_of_eq h_v27 (y := Eo.Term.String (SmtEval.native_string_lit "9")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v27]; decide)
  store_step with Store.apply_rep s14 v26 v27 _ _ hinv14 h64 h_v26 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s15, hinv15, h_v28⟩ growing hG carrying h_v18 h_v22 h_v23 dropping h_v26 h_v27 he_v27 hinv14 e_v27 s14 v26 v27
  store_step with Store.apply_rep s15 v23 v28 _ _ hinv15 h64 h_v23 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying h_v18 h_v22 dropping h_v23 h_v28 hinv15 s15 v23 v28
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s16 hinv16 h64 as ⟨v30, s17, hinv17, h_v30⟩ growing hG carrying h_v18 h_v22 h_v29 dropping hinv16 s16
  store_step with CtorSpec.eo_re_2e_2a.constant s17 hinv17 h64 as ⟨v31, s18, hinv18, h_v31⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 dropping hinv17 s17
  store_step with CtorSpec.eo_re_2erange.constant s18 hinv18 h64 as ⟨v32, s19, hinv19, h_v32⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 h_v31 dropping hinv18 s18
  step as ⟨e_v33, he_v33⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s19 _ _ rfl hinv19 h64 as ⟨v33, s20, hinv20, h_v33⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 h_v31 h_v32 dropping hinv19 s19
  replace h_v33 := Represents.rep_of_eq h_v33 (y := Eo.Term.String (SmtEval.native_string_lit "0")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v33]; decide)
  store_step with Store.apply_rep s20 v32 v33 _ _ hinv20 h64 h_v32 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s21, hinv21, h_v34⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 h_v31 dropping h_v32 h_v33 he_v33 hinv20 e_v33 s20 v32 v33
  step as ⟨e_v35, he_v35⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s21 _ _ rfl hinv21 h64 as ⟨v35, s22, hinv22, h_v35⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 h_v31 h_v34 dropping hinv21 s21
  replace h_v35 := Represents.rep_of_eq h_v35 (y := Eo.Term.String (SmtEval.native_string_lit "9")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v35]; decide)
  store_step with Store.apply_rep s22 v34 v35 _ _ hinv22 h64 h_v34 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s23, hinv23, h_v36⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 h_v31 dropping h_v34 h_v35 he_v35 hinv22 e_v35 s22 v34 v35
  store_step with Store.apply_rep s23 v31 v36 _ _ hinv23 h64 h_v31 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s24, hinv24, h_v37⟩ growing hG carrying h_v18 h_v22 h_v29 h_v30 dropping h_v31 h_v36 hinv23 s23 v31 v36
  store_step with Store.apply_rep s24 v30 v37 _ _ hinv24 h64 h_v30 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s25, hinv25, h_v38⟩ growing hG carrying h_v18 h_v22 h_v29 dropping h_v30 h_v37 hinv24 s24 v30 v37
  store_step with CtorSpec.eo_str_2eto_5fre.constant s25 hinv25 h64 as ⟨v39, s26, hinv26, h_v39⟩ growing hG carrying h_v18 h_v22 h_v29 h_v38 dropping hinv25 s25
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s26 _ _ rfl hinv26 h64 as ⟨v40, s27, hinv27, h_v40⟩ growing hG carrying h_v18 h_v22 h_v29 h_v38 h_v39 dropping hinv26 s26
  store_step with Store.apply_rep s27 v39 v40 _ _ hinv27 h64 h_v39 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s28, hinv28, h_v41⟩ growing hG carrying h_v18 h_v22 h_v29 h_v38 dropping h_v39 h_v40 hinv27 s27 v39 v40
  store_step with Store.apply_rep s28 v38 v41 _ _ hinv28 h64 h_v38 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s29, hinv29, h_v42⟩ growing hG carrying h_v18 h_v22 h_v29 dropping h_v38 h_v41 hinv28 s28 v38 v41
  store_step with Store.apply_rep s29 v29 v42 _ _ hinv29 h64 h_v29 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s30, hinv30, h_v43⟩ growing hG carrying h_v18 h_v22 dropping h_v29 h_v42 hinv29 s29 v29 v42
  store_step with Store.apply_rep s30 v22 v43 _ _ hinv30 h64 h_v22 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s31, hinv31, h_v44⟩ growing hG carrying h_v18 dropping h_v22 h_v43 hinv30 s30 v22 v43
  store_step with Store.apply_rep s31 v18 v44 _ _ hinv31 h64 h_v18 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s32, hinv32, h_v45⟩ growing hG carrying dropping h_v18 h_v44 hinv31 s31 v18 v44
  store_step with Store.literal_boolean_spec s32 true hinv32 h64 as ⟨v46, s33, hinv33, h_v46⟩ growing hG carrying h_v45 dropping hinv32 s32
  store_step with Store.apply_rep s33 v45 v46 _ _ hinv33 h64 h_v45 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s34, hinv34, h_v47⟩ growing hG carrying dropping h_v45 h_v46 hinv33 s33 v45 v46
  case_done hinv34 hG with h_v47 in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- logos's `__eo_prog_str_in_re_from_int_nemp_dig_range` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_in_re_from_int_nemp_dig_range x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_from_int_nemp_dig_range
  unfold EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_from_int_nemp_dig_range x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_from_int_nemp_dig_range.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_from_int_nemp_dig_range x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_inter_elim.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_inter_elim.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_re_2einter.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with CtorSpec.eo_re_2einter.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 h_v4 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v4 h_v7 hinv8 s8 v4 v7
  store_step with Store.apply_rep s9 v2 v8 _ _ hinv9 h64 h_v2 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 h_v8 hinv9 s9 v2 v8
  store_step with Store.apply_rep s10 v0 v9 _ _ hinv10 h64 h_v0 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v9 hinv10 s10 v0 v9
  store_step with CtorSpec.eo_and.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2ein_5fre.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v12 a0 _ _ hinv13 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 dropping h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v13 a1 _ _ hinv14 h64 h_v13 h_a1 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 h_v11 dropping h_a1 h_v13 hinv14 s14 v13
  store_step with Store.apply_rep s15 v11 v14 _ _ hinv15 h64 h_v11 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 dropping h_v11 h_v14 hinv15 s15 v11 v14
  store_step with CtorSpec.eo_and.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2ein_5fre.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 h_v15 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a0 _ _ hinv18 h64 h_v17 h_a0 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 dropping h_a0 h_v17 hinv18 s18 v17
  store_step with CtorSpec.eo_re_2einter.constant s19 hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 h_v18 dropping hinv19 s19
  store_step with CtorSpec.eo_re_2einter.constant s20 hinv20 h64 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 h_v18 h_v19 dropping hinv20 s20
  store_step with Store.apply_rep s21 v20 a2 _ _ hinv21 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a3 h_v10 h_v15 h_v16 h_v18 h_v19 dropping h_a2 h_v20 hinv21 s21 v20
  store_step with Store.apply_rep s22 v21 a3 _ _ hinv22 h64 h_v21 h_a3 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v10 h_v15 h_v16 h_v18 h_v19 dropping h_a3 h_v21 hinv22 s22 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s23 e_v23 (by rw [he_v23]; rfl) h_v19 h_v22 hinv23 h64 (hG.rem hrem) op_not_left_eo_re_2einter op_nil_apply_eo_re_2einter as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v10 h_v15 h_v16 h_v18 dropping h_v19 h_v22 he_v23 hinv23 e_v23 s23 v19 v22
  store_step with Store.apply_mk_rep s24 v18 v23 _ _ hinv24 h64 h_v18 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v10 h_v15 h_v16 dropping h_v18 h_v23 hinv24 s24 v18 v23
  store_step with Store.apply_mk_rep s25 v16 v24 _ _ hinv25 h64 h_v16 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v10 h_v15 dropping h_v16 h_v24 hinv25 s25 v16 v24
  store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_v10 h_v15 h_v25 dropping hinv26 s26
  store_step with Store.apply_mk_rep s27 v25 v26 _ _ hinv27 h64 h_v25 h_v26 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_v10 h_v15 dropping h_v25 h_v26 hinv27 s27 v25 v26
  store_step with Store.apply_mk_rep s28 v15 v27 _ _ hinv28 h64 h_v15 h_v27 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_v10 dropping h_v15 h_v27 hinv28 s28 v15 v27
  store_step with Store.apply_mk_rep s29 v10 v28 _ _ hinv29 h64 h_v10 h_v28 as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying dropping h_v10 h_v28 hinv29 s29 v10 v28
  case_done hinv30 hG with h_v29 in EoCases.__eo_prog_str_in_re_inter_elim.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_in_re_inter_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_in_re_inter_elim x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_inter_elim.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_inter_elim
  unfold EoCases.__eo_prog_str_in_re_inter_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_inter_elim x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_in_re_inter_elim.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_inter_elim x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_range_elim.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_range_elim.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v20 h_v21 dropping h_a4 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 hinv4 s4 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  pat_same v25 a2 with h_v25 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v27, s6, hinv6, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 dropping h_v24 h_v25 h_v26 hinv5 s5 v24 v25 v26
  pat_same v18 v27 with h_v18 h_v27 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_in_re_range_elim.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v28, s7, hinv7, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v18 h_v27 hinv6 s6 v18 v27
  store_step with CtorSpec.eo_str_2ein_5fre.constant s7 hinv7 h64 as ⟨v29, s8, hinv8, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 dropping hinv7 s7
  store_step with Store.apply_rep s8 v29 a0 _ _ hinv8 h64 h_v29 h_a0 (by ns_tac) (by ns_tac) as ⟨v30, s9, hinv9, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 dropping h_v29 hinv8 s8 v29
  store_step with CtorSpec.eo_re_2erange.constant s9 hinv9 h64 as ⟨v31, s10, hinv10, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v30 dropping hinv9 s9
  store_step with Store.apply_rep s10 v31 a1 _ _ hinv10 h64 h_v31 h_a1 (by ns_tac) (by ns_tac) as ⟨v32, s11, hinv11, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v30 dropping h_v31 hinv10 s10 v31
  store_step with Store.apply_rep s11 v32 a2 _ _ hinv11 h64 h_v32 h_a2 (by ns_tac) (by ns_tac) as ⟨v33, s12, hinv12, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 h_v30 dropping h_v32 hinv11 s11 v32
  store_step with Store.apply_rep s12 v30 v33 _ _ hinv12 h64 h_v30 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s13, hinv13, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_v28 dropping h_v30 h_v33 hinv12 s12 v30 v33
  store_step with Store.apply_rep s13 v28 v34 _ _ hinv13 h64 h_v28 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s14, hinv14, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v28 h_v34 hinv13 s13 v28 v34
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v36, s15, hinv15, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v35 dropping hinv14 s14
  store_step with CtorSpec.eo__3c_3d.constant s15 hinv15 h64 as ⟨v37, s16, hinv16, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v35 h_v36 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s16 hinv16 h64 as ⟨v38, s17, hinv17, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_v35 h_v36 h_v37 dropping hinv16 s16
  store_step with Store.apply_rep s17 v38 a1 _ _ hinv17 h64 h_v38 h_a1 (by ns_tac) (by ns_tac) as ⟨v39, s18, hinv18, h_v39⟩ growing hG carrying h_a0 h_a2 h_v35 h_v36 h_v37 dropping h_a1 h_v38 hinv17 s17 v38
  store_step with Store.apply_rep s18 v37 v39 _ _ hinv18 h64 h_v37 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s19, hinv19, h_v40⟩ growing hG carrying h_a0 h_a2 h_v35 h_v36 dropping h_v37 h_v39 hinv18 s18 v37 v39
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s19 hinv19 h64 as ⟨v41, s20, hinv20, h_v41⟩ growing hG carrying h_a0 h_a2 h_v35 h_v36 h_v40 dropping hinv19 s19
  store_step with Store.apply_rep s20 v41 a0 _ _ hinv20 h64 h_v41 h_a0 (by ns_tac) (by ns_tac) as ⟨v42, s21, hinv21, h_v42⟩ growing hG carrying h_a0 h_a2 h_v35 h_v36 h_v40 dropping h_v41 hinv20 s20 v41
  store_step with Store.apply_rep s21 v40 v42 _ _ hinv21 h64 h_v40 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s22, hinv22, h_v43⟩ growing hG carrying h_a0 h_a2 h_v35 h_v36 dropping h_v40 h_v42 hinv21 s21 v40 v42
  store_step with Store.apply_rep s22 v36 v43 _ _ hinv22 h64 h_v36 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s23, hinv23, h_v44⟩ growing hG carrying h_a0 h_a2 h_v35 dropping h_v36 h_v43 hinv22 s22 v36 v43
  store_step with CtorSpec.eo_and.constant s23 hinv23 h64 as ⟨v45, s24, hinv24, h_v45⟩ growing hG carrying h_a0 h_a2 h_v35 h_v44 dropping hinv23 s23
  store_step with CtorSpec.eo__3c_3d.constant s24 hinv24 h64 as ⟨v46, s25, hinv25, h_v46⟩ growing hG carrying h_a0 h_a2 h_v35 h_v44 h_v45 dropping hinv24 s24
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s25 hinv25 h64 as ⟨v47, s26, hinv26, h_v47⟩ growing hG carrying h_a0 h_a2 h_v35 h_v44 h_v45 h_v46 dropping hinv25 s25
  store_step with Store.apply_rep s26 v47 a0 _ _ hinv26 h64 h_v47 h_a0 (by ns_tac) (by ns_tac) as ⟨v48, s27, hinv27, h_v48⟩ growing hG carrying h_a2 h_v35 h_v44 h_v45 h_v46 dropping h_a0 h_v47 hinv26 s26 v47
  store_step with Store.apply_rep s27 v46 v48 _ _ hinv27 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s28, hinv28, h_v49⟩ growing hG carrying h_a2 h_v35 h_v44 h_v45 dropping h_v46 h_v48 hinv27 s27 v46 v48
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s28 hinv28 h64 as ⟨v50, s29, hinv29, h_v50⟩ growing hG carrying h_a2 h_v35 h_v44 h_v45 h_v49 dropping hinv28 s28
  store_step with Store.apply_rep s29 v50 a2 _ _ hinv29 h64 h_v50 h_a2 (by ns_tac) (by ns_tac) as ⟨v51, s30, hinv30, h_v51⟩ growing hG carrying h_v35 h_v44 h_v45 h_v49 dropping h_a2 h_v50 hinv29 s29 v50
  store_step with Store.apply_rep s30 v49 v51 _ _ hinv30 h64 h_v49 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s31, hinv31, h_v52⟩ growing hG carrying h_v35 h_v44 h_v45 dropping h_v49 h_v51 hinv30 s30 v49 v51
  store_step with Store.apply_rep s31 v45 v52 _ _ hinv31 h64 h_v45 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s32, hinv32, h_v53⟩ growing hG carrying h_v35 h_v44 dropping h_v45 h_v52 hinv31 s31 v45 v52
  store_step with Store.literal_boolean_spec s32 true hinv32 h64 as ⟨v54, s33, hinv33, h_v54⟩ growing hG carrying h_v35 h_v44 h_v53 dropping hinv32 s32
  store_step with Store.apply_rep s33 v53 v54 _ _ hinv33 h64 h_v53 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s34, hinv34, h_v55⟩ growing hG carrying h_v35 h_v44 dropping h_v53 h_v54 hinv33 s33 v53 v54
  store_step with Store.apply_rep s34 v44 v55 _ _ hinv34 h64 h_v44 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s35, hinv35, h_v56⟩ growing hG carrying h_v35 dropping h_v44 h_v55 hinv34 s34 v44 v55
  store_step with Store.apply_rep s35 v35 v56 _ _ hinv35 h64 h_v35 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s36, hinv36, h_v57⟩ growing hG carrying dropping h_v35 h_v56 hinv35 s35 v35 v56
  case_done hinv36 hG with h_v57 in EoCases.__eo_prog_str_in_re_range_elim.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25

/-- logos's `__eo_prog_str_in_re_range_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_in_re_range_elim x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_range_elim.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_range_elim
  unfold EoCases.__eo_prog_str_in_re_range_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_range_elim x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_in_re_range_elim.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_range_elim x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_sigma.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_sigma.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_sigma.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping hinv3 s3
  store_step with ih.eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s4 v12 v9 v14 v15 _ _ _ _ hinv4 h64 (hG.rem hrem) h_v12 h_v9 h_v14 h_v15 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v14 h_v15 hinv4 s4 v14 v15
  have h_req_v23 := (show requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma s5 v16 v2 v12 v9 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v16 v2 with h_v16 h_v2 using hinv5 hG
    req_stuck h_v16 as hq_v16 using hinv5 hG
    store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v16 hinv5 s5 v16
    store_step with CtorSpec.eo_str_2ein_5fre.constant s6 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v9 h_v12 h_v17 dropping hinv6 s6
    store_step with Store.apply_rep s7 v18 v12 _ _ hinv7 h64 h_v18 h_v12 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v2 h_v9 h_v17 dropping h_v12 h_v18 hinv7 s7 v12 v18
    store_step with Store.apply_rep s8 v19 v9 _ _ hinv8 h64 h_v19 h_v9 (by ns_tac) (by ns_tac) as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v2 h_v17 dropping h_v19 h_v9 hinv8 s8 v19 v9
    store_step with Store.apply_rep s9 v17 v20 _ _ hinv9 h64 h_v17 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_v2 dropping h_v17 h_v20 hinv9 s9 v17 v20
    store_step with Store.apply_rep s10 v21 v2 _ _ hinv10 h64 h_v21 h_v2 (by ns_tac) (by ns_tac) as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying dropping h_v2 h_v21 hinv10 s10 v2 v21
    req_done hinv11 hG with h_v22 using hq_v16)
  store_step with h_req_v23 as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying dropping h_req_v23 h_v12 h_v16 h_v2 h_v9 hinv5 s5 v12 v16 v2 v9
  case_done hinv12 hG with h_v23 in EoCases.__eo_prog_str_in_re_sigma.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- logos's `__eo_prog_str_in_re_sigma` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dsigma.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_in_re_sigma x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_sigma.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_sigma
  unfold EoCases.__eo_prog_str_in_re_sigma.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_sigma x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dsigma.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_sigma.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dsigma.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dsigma
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_sigma x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_sigma_star.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_sigma_star.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  pat_unapply h_v9 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v12 h_v15 h_v16 dropping h_v11 h_v13 h_v9 hinv2 s2 v11 v13 v9
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_in_re_sigma_star.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v12 h_v16 dropping h_v15 h_v17 hinv3 s3 v15 v17
  store_step with ih.eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s4 v12 v16 v18 _ _ _ hinv4 h64 (hG.rem hrem) h_v12 h_v16 h_v18 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v12 h_v16 dropping h_v18 hinv4 s4 v18
  have h_req_v28 := (show requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar s5 v19 v2 v12 v16 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v19 v2 with h_v19 h_v2 using hinv5 hG
    req_stuck h_v19 as hq_v19 using hinv5 hG
    store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v12 h_v16 dropping h_v19 hinv5 s5 v19
    store_step with CtorSpec.eo_str_2ein_5fre.constant s6 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v12 h_v16 h_v20 dropping hinv6 s6
    store_step with Store.apply_rep s7 v21 v12 _ _ hinv7 h64 h_v21 h_v12 (by ns_tac) (by ns_tac) as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v16 h_v20 dropping h_v12 h_v21 hinv7 s7 v12 v21
    store_step with CtorSpec.eo_re_2e_2a.constant s8 hinv8 h64 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v16 h_v20 h_v22 dropping hinv8 s8
    store_step with Store.apply_rep s9 v23 v16 _ _ hinv9 h64 h_v23 h_v16 (by ns_tac) (by ns_tac) as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v2 h_v20 h_v22 dropping h_v16 h_v23 hinv9 s9 v16 v23
    store_step with Store.apply_rep s10 v22 v24 _ _ hinv10 h64 h_v22 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_v2 h_v20 dropping h_v22 h_v24 hinv10 s10 v22 v24
    store_step with Store.apply_rep s11 v20 v25 _ _ hinv11 h64 h_v20 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_v2 dropping h_v20 h_v25 hinv11 s11 v20 v25
    store_step with Store.apply_rep s12 v26 v2 _ _ hinv12 h64 h_v26 h_v2 (by ns_tac) (by ns_tac) as ⟨v27, s13, hinv13, h_v27⟩ growing hG carrying dropping h_v2 h_v26 hinv12 s12 v2 v26
    req_done hinv13 hG with h_v27 using hq_v19)
  store_step with h_req_v28 as ⟨v28, s14, hinv14, h_v28⟩ growing hG carrying dropping h_req_v28 h_v12 h_v16 h_v19 h_v2 hinv5 s5 v12 v16 v19 v2
  case_done hinv14 hG with h_v28 in EoCases.__eo_prog_str_in_re_sigma_star.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16

/-- logos's `__eo_prog_str_in_re_sigma_star` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_in_re_sigma_star x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_sigma_star.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_sigma_star
  unfold EoCases.__eo_prog_str_in_re_sigma_star.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_sigma_star x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_in_re_sigma_star.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_sigma_star x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dsigma_2dstar_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_in_re_union_elim.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_in_re_union_elim.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_re_2eunion.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with CtorSpec.eo_re_2eunion.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 h_v4 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v2 dropping h_v4 h_v7 hinv8 s8 v4 v7
  store_step with Store.apply_rep s9 v2 v8 _ _ hinv9 h64 h_v2 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v2 h_v8 hinv9 s9 v2 v8
  store_step with Store.apply_rep s10 v0 v9 _ _ hinv10 h64 h_v0 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v9 hinv10 s10 v0 v9
  store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2ein_5fre.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v12 a0 _ _ hinv13 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 dropping h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v13 a1 _ _ hinv14 h64 h_v13 h_a1 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 h_v11 dropping h_a1 h_v13 hinv14 s14 v13
  store_step with Store.apply_rep s15 v11 v14 _ _ hinv15 h64 h_v11 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 dropping h_v11 h_v14 hinv15 s15 v11 v14
  store_step with CtorSpec.eo_or.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2ein_5fre.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a2 h_a3 h_v10 h_v15 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a0 _ _ hinv18 h64 h_v17 h_a0 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 dropping h_a0 h_v17 hinv18 s18 v17
  store_step with CtorSpec.eo_re_2eunion.constant s19 hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 h_v18 dropping hinv19 s19
  store_step with CtorSpec.eo_re_2eunion.constant s20 hinv20 h64 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a2 h_a3 h_v10 h_v15 h_v16 h_v18 h_v19 dropping hinv20 s20
  store_step with Store.apply_rep s21 v20 a2 _ _ hinv21 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a3 h_v10 h_v15 h_v16 h_v18 h_v19 dropping h_a2 h_v20 hinv21 s21 v20
  store_step with Store.apply_rep s22 v21 a3 _ _ hinv22 h64 h_v21 h_a3 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v10 h_v15 h_v16 h_v18 h_v19 dropping h_a3 h_v21 hinv22 s22 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s23 e_v23 (by rw [he_v23]; rfl) h_v19 h_v22 hinv23 h64 (hG.rem hrem) op_not_left_eo_re_2eunion op_nil_apply_eo_re_2eunion as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v10 h_v15 h_v16 h_v18 dropping h_v19 h_v22 he_v23 hinv23 e_v23 s23 v19 v22
  store_step with Store.apply_mk_rep s24 v18 v23 _ _ hinv24 h64 h_v18 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v10 h_v15 h_v16 dropping h_v18 h_v23 hinv24 s24 v18 v23
  store_step with Store.apply_mk_rep s25 v16 v24 _ _ hinv25 h64 h_v16 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v10 h_v15 dropping h_v16 h_v24 hinv25 s25 v16 v24
  store_step with Store.literal_boolean_spec s26 false hinv26 h64 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_v10 h_v15 h_v25 dropping hinv26 s26
  store_step with Store.apply_mk_rep s27 v25 v26 _ _ hinv27 h64 h_v25 h_v26 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_v10 h_v15 dropping h_v25 h_v26 hinv27 s27 v25 v26
  store_step with Store.apply_mk_rep s28 v15 v27 _ _ hinv28 h64 h_v15 h_v27 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_v10 dropping h_v15 h_v27 hinv28 s28 v15 v27
  store_step with Store.apply_mk_rep s29 v10 v28 _ _ hinv29 h64 h_v10 h_v28 as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying dropping h_v10 h_v28 hinv29 s29 v10 v28
  case_done hinv30 hG with h_v29 in EoCases.__eo_prog_str_in_re_union_elim.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_in_re_union_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_in_re_union_elim x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_in_re_union_elim.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_in_re_union_elim
  unfold EoCases.__eo_prog_str_in_re_union_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_in_re_union_elim x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_in_re_union_elim.case_0

theorem eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_in_re_union_elim x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_contains_concat_pre.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_contains_concat_pre.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_str_2eindexof.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a3 _ _ hinv6 h64 h_v5 h_a3 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v4 dropping h_a3 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a2 _ _ hinv7 h64 h_v6 h_a2 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v2 h_v4 dropping h_a2 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v2 dropping h_v4 h_v7 hinv8 s8 v4 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s9 e_v9 (by rw [he_v9]; rfl) h_v2 h_a0 h_v8 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 h_v8 he_v9 hinv9 e_v9 s9 v2 v8
  store_step with Store.apply_mk_rep s10 v1 v9 _ _ hinv10 h64 h_v1 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v9 hinv10 s10 v1 v9
  store_step with Store.apply_mk_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v10 hinv11 s11 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v0 h_v11 dropping hinv12 s12
  store_step with Store.apply_mk_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_mk_rep s14 v0 v13 _ _ hinv14 h64 h_v0 h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v13 hinv14 s14 v0 v13
  store_step with CtorSpec.eo_str_2eindexof.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 h_v17 dropping hinv18 s18
  store_step with Store.apply_rep s19 v18 a1 _ _ hinv19 h64 h_v18 h_a1 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 h_v17 dropping h_v18 hinv19 s19 v18
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s20 hinv20 h64 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 h_v17 h_v19 dropping hinv20 s20
  store_step with ih.eo__24eo_5ftypeof s21 a0 _ hinv21 h64 (hG.rem hrem) h_a0 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 h_v17 h_v19 h_v20 dropping hinv21 s21
  store_step with ih.eo__24eo_5fnil s22 v20 v21 _ _ hinv22 h64 (hG.rem hrem) h_v20 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 h_v17 h_v19 dropping h_v20 h_v21 hinv22 s22 v20 v21
  store_step with Store.apply_mk_rep s23 v19 v22 _ _ hinv23 h64 h_v19 h_v22 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a0 h_a1 h_v14 h_v15 h_v16 h_v17 dropping h_v19 h_v22 hinv23 s23 v19 v22
  step as ⟨e_v24, he_v24⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s24 e_v24 (by rw [he_v24]; rfl) h_v17 h_a0 h_v23 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_a1 h_v14 h_v15 h_v16 dropping h_a0 h_v17 h_v23 he_v24 hinv24 e_v24 s24 v17 v23
  step as ⟨e_v25, he_v25⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s25 e_v25 (by rw [he_v25]; rfl) h_v16 h_v24 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_a1 h_v14 h_v15 dropping h_v16 h_v24 he_v25 hinv25 e_v25 s25 v16 v24
  store_step with Store.apply_mk_rep s26 v15 v25 _ _ hinv26 h64 h_v15 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_a1 h_v14 dropping h_v15 h_v25 hinv26 s26 v15 v25
  store_step with Store.apply_mk_rep s27 v26 a1 _ _ hinv27 h64 h_v26 h_a1 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_v14 dropping h_a1 h_v26 hinv27 s27 v26
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s28 0#u32 (0) (by rfl) hinv28 h64 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_v14 h_v27 dropping hinv28 s28
  store_step with Store.apply_mk_rep s29 v27 v28 _ _ hinv29 h64 h_v27 h_v28 as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying h_v14 dropping h_v27 h_v28 hinv29 s29 v27 v28
  store_step with Store.apply_mk_rep s30 v14 v29 _ _ hinv30 h64 h_v14 h_v29 as ⟨v30, s31, hinv31, h_v30⟩ growing hG carrying dropping h_v14 h_v29 hinv30 s30 v14 v29
  case_done hinv31 hG with h_v30 in EoCases.__eo_prog_str_indexof_contains_concat_pre.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_indexof_contains_concat_pre` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_contains_concat_pre x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_contains_concat_pre.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_contains_concat_pre
  unfold EoCases.__eo_prog_str_indexof_contains_concat_pre.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_contains_concat_pre x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_indexof_contains_concat_pre.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_contains_concat_pre x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_contains_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_contains_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_same v18 a2 with h_v18 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v11 h_v20 hinv4 s4 v11 v20
  pat_same v4 v21 with h_v4 h_v21 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v23, x_v23, h_v23⟩ else hinv5 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v23 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v26 h_v28 h_v29 dropping h_a5 h_v21 h_v23 h_v25 h_v4 hinv5 s5 v21 v23 v25 v4
  pat_same v28 v30 with h_v28 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v29 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v26 h_v33 h_v35 h_v36 dropping h_v28 h_v29 h_v30 h_v32 hinv6 s6 v28 v29 v30 v32
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v36 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s7 hinv7 h64 as ⟨v47, s8, hinv8, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v26 h_v33 h_v40 h_v43 h_v45 h_v46 dropping h_v35 h_v36 h_v37 h_v39 h_v42 hinv7 s7 v35 v36 v37 v39 v42
  pat_same v45 v47 with h_v45 h_v47 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_same v46 a0 with h_v46 h_a0 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_same v43 a3 with h_v43 h_a3 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_unapply h_v40 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo_str_2elen.constant s8 hinv8 h64 as ⟨v51, s9, hinv9, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v26 h_v33 h_v49 h_v50 dropping h_v40 h_v43 h_v45 h_v46 h_v47 hinv8 s8 v40 v43 v45 v46 v47
  pat_same v49 v51 with h_v49 h_v51 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_same v50 a0 with h_v50 h_a0 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  pat_same v33 a2 with h_v33 h_a2 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v52, s10, hinv10, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v26 dropping h_v33 h_v49 h_v50 h_v51 hinv9 s9 v33 v49 v50 v51
  pat_same v26 v52 with h_v26 h_v52 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_contains_pre.case_0
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v53, s11, hinv11, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v26 h_v52 hinv10 s10 v26 v52
  store_step with CtorSpec.eo_str_2eindexof.constant s11 hinv11 h64 as ⟨v54, s12, hinv12, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v53 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v55, s13, hinv13, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v53 h_v54 dropping hinv12 s12
  store_step with Store.apply_rep s13 v55 a0 _ _ hinv13 h64 h_v55 h_a0 (by ns_tac) (by ns_tac) as ⟨v56, s14, hinv14, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v53 h_v54 dropping h_v55 hinv13 s13 v55
  store_step with Store.apply_rep s14 v56 a1 _ _ hinv14 h64 h_v56 h_a1 (by ns_tac) (by ns_tac) as ⟨v57, s15, hinv15, h_v57⟩ growing hG carrying h_a0 h_a2 h_a3 h_v53 h_v54 dropping h_a1 h_v56 hinv14 s14 v56
  store_step with Store.apply_rep s15 v54 v57 _ _ hinv15 h64 h_v54 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s16, hinv16, h_v58⟩ growing hG carrying h_a0 h_a2 h_a3 h_v53 dropping h_v54 h_v57 hinv15 s15 v54 v57
  store_step with Store.apply_rep s16 v58 a2 _ _ hinv16 h64 h_v58 h_a2 (by ns_tac) (by ns_tac) as ⟨v59, s17, hinv17, h_v59⟩ growing hG carrying h_a0 h_a2 h_a3 h_v53 dropping h_v58 hinv16 s16 v58
  store_step with Store.apply_rep s17 v59 a3 _ _ hinv17 h64 h_v59 h_a3 (by ns_tac) (by ns_tac) as ⟨v60, s18, hinv18, h_v60⟩ growing hG carrying h_a0 h_a2 h_a3 h_v53 dropping h_v59 hinv17 s17 v59
  store_step with Store.apply_rep s18 v53 v60 _ _ hinv18 h64 h_v53 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s19, hinv19, h_v61⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_v53 h_v60 hinv18 s18 v53 v60
  store_step with CtorSpec.eo_str_2eindexof.constant s19 hinv19 h64 as ⟨v62, s20, hinv20, h_v62⟩ growing hG carrying h_a0 h_a2 h_a3 h_v61 dropping hinv19 s19
  store_step with Store.apply_rep s20 v62 a0 _ _ hinv20 h64 h_v62 h_a0 (by ns_tac) (by ns_tac) as ⟨v63, s21, hinv21, h_v63⟩ growing hG carrying h_a2 h_a3 h_v61 dropping h_a0 h_v62 hinv20 s20 v62
  store_step with Store.apply_rep s21 v63 a2 _ _ hinv21 h64 h_v63 h_a2 (by ns_tac) (by ns_tac) as ⟨v64, s22, hinv22, h_v64⟩ growing hG carrying h_a3 h_v61 dropping h_a2 h_v63 hinv21 s21 v63
  store_step with Store.apply_rep s22 v64 a3 _ _ hinv22 h64 h_v64 h_a3 (by ns_tac) (by ns_tac) as ⟨v65, s23, hinv23, h_v65⟩ growing hG carrying h_v61 dropping h_a3 h_v64 hinv22 s22 v64
  store_step with Store.apply_rep s23 v61 v65 _ _ hinv23 h64 h_v61 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s24, hinv24, h_v66⟩ growing hG carrying dropping h_v61 h_v65 hinv23 s23 v61 v65
  case_done hinv24 hG with h_v66 in EoCases.__eo_prog_str_indexof_contains_pre.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v25 hn_v26 hn_v28 hn_v29 hn_v32 hn_v33 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v45 hn_v46 hn_v49 hn_v50

/-- logos's `__eo_prog_str_indexof_contains_pre` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_indexof_contains_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_contains_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_contains_pre
  unfold EoCases.__eo_prog_str_indexof_contains_pre.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_contains_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_indexof_contains_pre.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_contains_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_eq_irr.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_eq_irr.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo__3c_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v27 h_v28 dropping h_a5 h_v20 h_v22 h_v24 h_v4 hinv4 s4 v20 v22 v24 v4
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo__3c_3d.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v32 h_v34 h_v35 dropping h_v27 h_v28 h_v29 h_v31 hinv5 s5 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v35 a3 with h_v35 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v40, s7, hinv7, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 h_v38 h_v39 dropping h_v32 h_v34 h_v35 h_v36 hinv6 s6 v32 v34 v35 v36
  pat_same v38 v40 with h_v38 h_v40 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v39 a2 with h_v39 h_a2 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v41, s8, hinv8, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v25 dropping h_v38 h_v39 h_v40 hinv7 s7 v38 v39 v40
  pat_same v25 v41 with h_v25 h_v41 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v43, x_v43, h_v43⟩ else hinv8 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v43 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v45 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v50, s9, hinv9, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v46 h_v48 h_v49 dropping h_a6 h_v25 h_v41 h_v43 h_v45 hinv8 s8 v25 v41 v43 v45
  pat_same v48 v50 with h_v48 h_v50 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v49 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v55 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s9 hinv9 h64 as ⟨v60, s10, hinv10, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v46 h_v53 h_v56 h_v58 h_v59 dropping h_v48 h_v49 h_v50 h_v52 h_v55 hinv9 s9 v48 v49 v50 v52 v55
  pat_same v58 v60 with h_v58 h_v60 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v59 a0 with h_v59 h_a0 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v56 a3 with h_v56 h_a3 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v53 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo_str_2elen.constant s10 hinv10 h64 as ⟨v64, s11, hinv11, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v46 h_v62 h_v63 dropping h_v53 h_v56 h_v58 h_v59 h_v60 hinv10 s10 v53 v56 v58 v59 v60
  pat_same v62 v64 with h_v62 h_v64 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v63 a0 with h_v63 h_a0 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v46 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v69 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s11 hinv11 h64 as ⟨v74, s12, hinv12, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v67 h_v70 h_v72 h_v73 dropping h_v46 h_v62 h_v63 h_v64 h_v66 h_v69 hinv11 s11 v46 v62 v63 v64 v66 v69
  pat_same v72 v74 with h_v72 h_v74 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v73 a2 with h_v73 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v70 a3 with h_v70 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_unapply h_v67 as ⟨v76, v77, x_v76, x_v77, h_v76, h_v77, hn_v76, hn_v77⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo_str_2elen.constant s12 hinv12 h64 as ⟨v78, s13, hinv13, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v76 h_v77 dropping h_v67 h_v70 h_v72 h_v73 h_v74 hinv12 s12 v67 v70 v72 v73 v74
  pat_same v76 v78 with h_v76 h_v78 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  pat_same v77 a2 with h_v77 h_a2 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_indexof_eq_irr.case_0
  store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v79, s14, hinv14, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v76 h_v77 h_v78 hinv13 s13 v76 v77 v78
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v80, s15, hinv15, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v79 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2eindexof.constant s15 hinv15 h64 as ⟨v81, s16, hinv16, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v79 h_v80 dropping hinv15 s15
  store_step with Store.apply_rep s16 v81 a0 _ _ hinv16 h64 h_v81 h_a0 (by ns_tac) (by ns_tac) as ⟨v82, s17, hinv17, h_v82⟩ growing hG carrying h_a1 h_a2 h_a3 h_v79 h_v80 dropping h_a0 h_v81 hinv16 s16 v81
  store_step with Store.apply_rep s17 v82 a1 _ _ hinv17 h64 h_v82 h_a1 (by ns_tac) (by ns_tac) as ⟨v83, s18, hinv18, h_v83⟩ growing hG carrying h_a1 h_a2 h_a3 h_v79 h_v80 dropping h_v82 hinv17 s17 v82
  store_step with Store.apply_rep s18 v83 a3 _ _ hinv18 h64 h_v83 h_a3 (by ns_tac) (by ns_tac) as ⟨v84, s19, hinv19, h_v84⟩ growing hG carrying h_a1 h_a2 h_a3 h_v79 h_v80 dropping h_v83 hinv18 s18 v83
  store_step with Store.apply_rep s19 v80 v84 _ _ hinv19 h64 h_v80 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s20, hinv20, h_v85⟩ growing hG carrying h_a1 h_a2 h_a3 h_v79 dropping h_v80 h_v84 hinv19 s19 v80 v84
  store_step with CtorSpec.eo_str_2eindexof.constant s20 hinv20 h64 as ⟨v86, s21, hinv21, h_v86⟩ growing hG carrying h_a1 h_a2 h_a3 h_v79 h_v85 dropping hinv20 s20
  store_step with Store.apply_rep s21 v86 a2 _ _ hinv21 h64 h_v86 h_a2 (by ns_tac) (by ns_tac) as ⟨v87, s22, hinv22, h_v87⟩ growing hG carrying h_a1 h_a3 h_v79 h_v85 dropping h_a2 h_v86 hinv21 s21 v86
  store_step with Store.apply_rep s22 v87 a1 _ _ hinv22 h64 h_v87 h_a1 (by ns_tac) (by ns_tac) as ⟨v88, s23, hinv23, h_v88⟩ growing hG carrying h_a3 h_v79 h_v85 dropping h_a1 h_v87 hinv22 s22 v87
  store_step with Store.apply_rep s23 v88 a3 _ _ hinv23 h64 h_v88 h_a3 (by ns_tac) (by ns_tac) as ⟨v89, s24, hinv24, h_v89⟩ growing hG carrying h_v79 h_v85 dropping h_a3 h_v88 hinv23 s23 v88
  store_step with Store.apply_rep s24 v85 v89 _ _ hinv24 h64 h_v85 h_v89 (by ns_tac) (by ns_tac) as ⟨v90, s25, hinv25, h_v90⟩ growing hG carrying h_v79 dropping h_v85 h_v89 hinv24 s24 v85 v89
  store_step with Store.apply_rep s25 v79 v90 _ _ hinv25 h64 h_v79 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s26, hinv26, h_v91⟩ growing hG carrying dropping h_v79 h_v90 hinv25 s25 v79 v90
  store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v92, s27, hinv27, h_v92⟩ growing hG carrying h_v91 dropping hinv26 s26
  store_step with Store.apply_rep s27 v91 v92 _ _ hinv27 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s28, hinv28, h_v93⟩ growing hG carrying dropping h_v91 h_v92 hinv27 s27 v91 v92
  case_done hinv28 hG with h_v93 in EoCases.__eo_prog_str_indexof_eq_irr.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v45 hn_v46 hn_v48 hn_v49 hn_v52 hn_v53 hn_v55 hn_v56 hn_v58 hn_v59 hn_v62 hn_v63 hn_v66 hn_v67 hn_v69 hn_v70 hn_v72 hn_v73 hn_v76 hn_v77

/-- logos's `__eo_prog_str_indexof_eq_irr` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_indexof_eq_irr x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_eq_irr.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_eq_irr
  unfold EoCases.__eo_prog_str_indexof_eq_irr.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_eq_irr x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_indexof_eq_irr.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_eq_irr x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_find_emp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_find_emp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v18 h_v20 h_v21 dropping h_a4 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo__3e_3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v18 h_v25 h_v31 h_v32 dropping h_v27 h_v28 h_v29 hinv5 s5 v27 v28 v29
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_same v32 a0 with h_v32 h_a0 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_same v25 a2 with h_v25 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v18 dropping h_v25 h_v31 h_v32 h_v33 hinv6 s6 v25 v31 v32 v33
  pat_same v18 v34 with h_v18 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v36, x_v36, h_v36⟩ else hinv7 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v36 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v38 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v43, s8, hinv8, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_v39 h_v41 h_v42 dropping h_a5 h_v18 h_v34 h_v36 h_v38 hinv7 s7 v18 v34 v36 v38
  pat_same v41 v43 with h_v41 h_v43 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_unapply h_v45 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo__3e_3d.constant s8 hinv8 h64 as ⟨v50, s9, hinv9, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_v39 h_v46 h_v48 h_v49 dropping h_v41 h_v42 h_v43 h_v45 hinv8 s8 v41 v42 v43 v45
  pat_same v48 v50 with h_v48 h_v50 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  pat_same v49 a2 with h_v49 h_a2 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by rfl) hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_v39 h_v46 dropping h_v48 h_v49 h_v50 hinv9 s9 v48 v49 v50
  pat_same v46 v51 with h_v46 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v52, s11, hinv11, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_v39 dropping h_v46 h_v51 hinv10 s10 v46 v51
  pat_same v39 v52 with h_v39 h_v52 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_find_emp.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v53, s12, hinv12, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v39 h_v52 hinv11 s11 v39 v52
  store_step with CtorSpec.eo_str_2eindexof.constant s12 hinv12 h64 as ⟨v54, s13, hinv13, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_v53 dropping hinv12 s12
  store_step with Store.apply_rep s13 v54 a0 _ _ hinv13 h64 h_v54 h_a0 (by ns_tac) (by ns_tac) as ⟨v55, s14, hinv14, h_v55⟩ growing hG carrying h_a1 h_a2 h_v53 dropping h_a0 h_v54 hinv13 s13 v54
  store_step with Store.apply_rep s14 v55 a1 _ _ hinv14 h64 h_v55 h_a1 (by ns_tac) (by ns_tac) as ⟨v56, s15, hinv15, h_v56⟩ growing hG carrying h_a2 h_v53 dropping h_a1 h_v55 hinv14 s14 v55
  store_step with Store.apply_rep s15 v56 a2 _ _ hinv15 h64 h_v56 h_a2 (by ns_tac) (by ns_tac) as ⟨v57, s16, hinv16, h_v57⟩ growing hG carrying h_a2 h_v53 dropping h_v56 hinv15 s15 v56
  store_step with Store.apply_rep s16 v53 v57 _ _ hinv16 h64 h_v53 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s17, hinv17, h_v58⟩ growing hG carrying h_a2 dropping h_v53 h_v57 hinv16 s16 v53 v57
  store_step with Store.apply_rep s17 v58 a2 _ _ hinv17 h64 h_v58 h_a2 (by ns_tac) (by ns_tac) as ⟨v59, s18, hinv18, h_v59⟩ growing hG carrying dropping h_a2 h_v58 hinv17 s17 v58
  case_done hinv18 hG with h_v59 in EoCases.__eo_prog_str_indexof_find_emp.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v38 hn_v39 hn_v41 hn_v42 hn_v45 hn_v46 hn_v48 hn_v49

/-- logos's `__eo_prog_str_indexof_find_emp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_indexof_find_emp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_find_emp.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_find_emp
  unfold EoCases.__eo_prog_str_indexof_find_emp.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_find_emp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_find_emp.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_find_emp x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_len.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_len.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_same v18 a1 with h_v18 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v11 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with CtorSpec.eo__2d.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v22 h_v24 h_v25 dropping h_v11 h_v17 h_v18 h_v19 h_v21 hinv3 s3 v11 v17 v18 v19 v21
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v30, s5, hinv5, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v22 h_v28 h_v29 dropping h_v24 h_v25 h_v26 hinv4 s4 v24 v25 v26
  pat_same v28 v30 with h_v28 h_v30 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_same v29 a0 with h_v29 h_a0 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len.case_0
  pat_same v22 a2 with h_v22 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v31, s6, hinv6, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v22 h_v28 h_v29 h_v30 hinv5 s5 v22 v28 v29 v30
  pat_same v4 v31 with h_v4 h_v31 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_len.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v32, s7, hinv7, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v31 h_v4 hinv6 s6 v31 v4
  store_step with CtorSpec.eo_str_2eindexof.constant s7 hinv7 h64 as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v32 dropping hinv7 s7
  store_step with Store.apply_rep s8 v33 a0 _ _ hinv8 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s9, hinv9, h_v34⟩ growing hG carrying h_a1 h_a2 h_v32 dropping h_a0 h_v33 hinv8 s8 v33
  store_step with Store.apply_rep s9 v34 a1 _ _ hinv9 h64 h_v34 h_a1 (by ns_tac) (by ns_tac) as ⟨v35, s10, hinv10, h_v35⟩ growing hG carrying h_a2 h_v32 dropping h_a1 h_v34 hinv9 s9 v34
  store_step with Store.apply_rep s10 v35 a2 _ _ hinv10 h64 h_v35 h_a2 (by ns_tac) (by ns_tac) as ⟨v36, s11, hinv11, h_v36⟩ growing hG carrying h_v32 dropping h_a2 h_v35 hinv10 s10 v35
  store_step with Store.apply_rep s11 v32 v36 _ _ hinv11 h64 h_v32 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s12, hinv12, h_v37⟩ growing hG carrying dropping h_v32 h_v36 hinv11 s11 v32 v36
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s12 1#u32 (-1) (by rfl) hinv12 h64 as ⟨v38, s13, hinv13, h_v38⟩ growing hG carrying h_v37 dropping hinv12 s12
  store_step with Store.apply_rep s13 v37 v38 _ _ hinv13 h64 h_v37 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s14, hinv14, h_v39⟩ growing hG carrying dropping h_v37 h_v38 hinv13 s13 v37 v38
  case_done hinv14 hG with h_v39 in EoCases.__eo_prog_str_indexof_len.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29

/-- logos's `__eo_prog_str_indexof_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_len x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_len.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_len
  unfold EoCases.__eo_prog_str_indexof_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_len x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_len.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dlen.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dlen s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_len x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_len_oob.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_len_oob.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_same v15 a1 with h_v15 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v23 h_v24 dropping h_a6 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo__3e.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 h_v30 h_v31 dropping h_v23 h_v24 h_v25 h_v27 hinv4 s4 v23 v24 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 h_v34 h_v35 dropping h_v30 h_v31 h_v32 hinv5 s5 v30 v31 v32
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  pat_same v35 a2 with h_v35 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 dropping h_v34 h_v35 h_v36 hinv6 s6 v34 v35 v36
  pat_same v28 v37 with h_v28 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v38, s8, hinv8, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v28 h_v37 hinv7 s7 v28 v37
  pat_same v21 v38 with h_v21 h_v38 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_len_oob.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v39, s9, hinv9, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v21 h_v38 hinv8 s8 v21 v38
  store_step with CtorSpec.eo_str_2eindexof.constant s9 hinv9 h64 as ⟨v40, s10, hinv10, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v39 dropping hinv9 s9
  store_step with Store.apply_rep s10 v40 a0 _ _ hinv10 h64 h_v40 h_a0 (by ns_tac) (by ns_tac) as ⟨v41, s11, hinv11, h_v41⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v39 dropping h_a0 h_v40 hinv10 s10 v40
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v42, s12, hinv12, h_v42⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v39 h_v41 dropping hinv11 s11
  store_step with Store.apply_rep s12 v42 a1 _ _ hinv12 h64 h_v42 h_a1 (by ns_tac) (by ns_tac) as ⟨v43, s13, hinv13, h_v43⟩ growing hG carrying h_a2 h_a3 h_a4 h_v39 h_v41 dropping h_a1 h_v42 hinv12 s12 v42
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v44, s14, hinv14, h_v44⟩ growing hG carrying h_a2 h_a3 h_a4 h_v39 h_v41 h_v43 dropping hinv13 s13
  store_step with Store.apply_rep s14 v44 a2 _ _ hinv14 h64 h_v44 h_a2 (by ns_tac) (by ns_tac) as ⟨v45, s15, hinv15, h_v45⟩ growing hG carrying h_a3 h_a4 h_v39 h_v41 h_v43 dropping h_a2 h_v44 hinv14 s14 v44
  store_step with Store.apply_rep s15 v45 a3 _ _ hinv15 h64 h_v45 h_a3 (by ns_tac) (by ns_tac) as ⟨v46, s16, hinv16, h_v46⟩ growing hG carrying h_a4 h_v39 h_v41 h_v43 dropping h_a3 h_v45 hinv15 s15 v45
  store_step with Store.apply_rep s16 v43 v46 _ _ hinv16 h64 h_v43 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s17, hinv17, h_v47⟩ growing hG carrying h_a4 h_v39 h_v41 dropping h_v43 h_v46 hinv16 s16 v43 v46
  store_step with Store.apply_rep s17 v41 v47 _ _ hinv17 h64 h_v41 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s18, hinv18, h_v48⟩ growing hG carrying h_a4 h_v39 dropping h_v41 h_v47 hinv17 s17 v41 v47
  store_step with Store.apply_rep s18 v48 a4 _ _ hinv18 h64 h_v48 h_a4 (by ns_tac) (by ns_tac) as ⟨v49, s19, hinv19, h_v49⟩ growing hG carrying h_v39 dropping h_a4 h_v48 hinv18 s18 v48
  store_step with Store.apply_rep s19 v39 v49 _ _ hinv19 h64 h_v39 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s20, hinv20, h_v50⟩ growing hG carrying dropping h_v39 h_v49 hinv19 s19 v39 v49
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v51, s21, hinv21, h_v51⟩ growing hG carrying h_v50 dropping hinv20 s20
  store_step with Store.apply_rep s21 v50 v51 _ _ hinv21 h64 h_v50 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s22, hinv22, h_v52⟩ growing hG carrying dropping h_v50 h_v51 hinv21 s21 v50 v51
  case_done hinv22 hG with h_v52 in EoCases.__eo_prog_str_indexof_len_oob.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28 hn_v30 hn_v31 hn_v34 hn_v35

/-- logos's `__eo_prog_str_indexof_len_oob` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_indexof_len_oob x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_len_oob.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_len_oob
  unfold EoCases.__eo_prog_str_indexof_len_oob.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_len_oob x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_indexof_len_oob.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_len_oob x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_len_oob2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_len_oob2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_same v15 a1 with h_v15 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v23 h_v24 dropping h_a6 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo__3e.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 h_v30 h_v31 dropping h_v23 h_v24 h_v25 h_v27 hinv4 s4 v23 v24 v25 v27
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 h_v34 h_v35 dropping h_v30 h_v31 h_v32 hinv5 s5 v30 v31 v32
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  pat_same v35 a2 with h_v35 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v28 dropping h_v34 h_v35 h_v36 hinv6 s6 v34 v35 v36
  pat_same v28 v37 with h_v28 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v38, s8, hinv8, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v28 h_v37 hinv7 s7 v28 v37
  pat_same v21 v38 with h_v21 h_v38 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_len_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v39, s9, hinv9, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v21 h_v38 hinv8 s8 v21 v38
  store_step with CtorSpec.eo_str_2eindexof.constant s9 hinv9 h64 as ⟨v40, s10, hinv10, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v39 dropping hinv9 s9
  store_step with Store.apply_rep s10 v40 a0 _ _ hinv10 h64 h_v40 h_a0 (by ns_tac) (by ns_tac) as ⟨v41, s11, hinv11, h_v41⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v39 dropping h_a0 h_v40 hinv10 s10 v40
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v42, s12, hinv12, h_v42⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v39 h_v41 dropping hinv11 s11
  store_step with Store.apply_rep s12 v42 a2 _ _ hinv12 h64 h_v42 h_a2 (by ns_tac) (by ns_tac) as ⟨v43, s13, hinv13, h_v43⟩ growing hG carrying h_a1 h_a3 h_a4 h_v39 h_v41 dropping h_a2 h_v42 hinv12 s12 v42
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v44, s14, hinv14, h_v44⟩ growing hG carrying h_a1 h_a3 h_a4 h_v39 h_v41 h_v43 dropping hinv13 s13
  store_step with Store.apply_rep s14 v44 a1 _ _ hinv14 h64 h_v44 h_a1 (by ns_tac) (by ns_tac) as ⟨v45, s15, hinv15, h_v45⟩ growing hG carrying h_a3 h_a4 h_v39 h_v41 h_v43 dropping h_a1 h_v44 hinv14 s14 v44
  store_step with Store.apply_rep s15 v45 a3 _ _ hinv15 h64 h_v45 h_a3 (by ns_tac) (by ns_tac) as ⟨v46, s16, hinv16, h_v46⟩ growing hG carrying h_a4 h_v39 h_v41 h_v43 dropping h_a3 h_v45 hinv15 s15 v45
  store_step with Store.apply_rep s16 v43 v46 _ _ hinv16 h64 h_v43 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s17, hinv17, h_v47⟩ growing hG carrying h_a4 h_v39 h_v41 dropping h_v43 h_v46 hinv16 s16 v43 v46
  store_step with Store.apply_rep s17 v41 v47 _ _ hinv17 h64 h_v41 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s18, hinv18, h_v48⟩ growing hG carrying h_a4 h_v39 dropping h_v41 h_v47 hinv17 s17 v41 v47
  store_step with Store.apply_rep s18 v48 a4 _ _ hinv18 h64 h_v48 h_a4 (by ns_tac) (by ns_tac) as ⟨v49, s19, hinv19, h_v49⟩ growing hG carrying h_v39 dropping h_a4 h_v48 hinv18 s18 v48
  store_step with Store.apply_rep s19 v39 v49 _ _ hinv19 h64 h_v39 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s20, hinv20, h_v50⟩ growing hG carrying dropping h_v39 h_v49 hinv19 s19 v39 v49
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v51, s21, hinv21, h_v51⟩ growing hG carrying h_v50 dropping hinv20 s20
  store_step with Store.apply_rep s21 v50 v51 _ _ hinv21 h64 h_v50 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s22, hinv22, h_v52⟩ growing hG carrying dropping h_v50 h_v51 hinv21 s21 v50 v51
  case_done hinv22 hG with h_v52 in EoCases.__eo_prog_str_indexof_len_oob2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28 hn_v30 hn_v31 hn_v34 hn_v35

/-- logos's `__eo_prog_str_indexof_len_oob2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_indexof_len_oob2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_len_oob2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_len_oob2
  unfold EoCases.__eo_prog_str_indexof_len_oob2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_len_oob2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_indexof_len_oob2.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2 s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_len_oob2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_no_contains.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_no_contains.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s2 hinv2 h64 as ⟨v25, s3, hinv3, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v18 h_v21 h_v23 h_v24 dropping h_v13 h_v14 h_v15 h_v17 h_v20 hinv2 s2 v13 v14 v15 v17 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_same v24 a0 with h_v24 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_same v21 a2 with h_v21 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_unapply h_v18 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v29, s4, hinv4, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v27 h_v28 dropping h_v18 h_v21 h_v23 h_v24 h_v25 hinv3 s3 v18 v21 v23 v24 v25
  pat_same v27 v29 with h_v27 h_v29 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_same v28 a0 with h_v28 h_a0 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v30, s5, hinv5, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v11 h_v27 h_v28 h_v29 hinv4 s4 v11 v27 v28 v29
  pat_same v4 v30 with h_v4 h_v30 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_no_contains.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v31, s6, hinv6, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v30 h_v4 hinv5 s5 v30 v4
  store_step with CtorSpec.eo_str_2eindexof.constant s6 hinv6 h64 as ⟨v32, s7, hinv7, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v31 dropping hinv6 s6
  store_step with Store.apply_rep s7 v32 a0 _ _ hinv7 h64 h_v32 h_a0 (by ns_tac) (by ns_tac) as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying h_a1 h_a2 h_v31 dropping h_a0 h_v32 hinv7 s7 v32
  store_step with Store.apply_rep s8 v33 a1 _ _ hinv8 h64 h_v33 h_a1 (by ns_tac) (by ns_tac) as ⟨v34, s9, hinv9, h_v34⟩ growing hG carrying h_a2 h_v31 dropping h_a1 h_v33 hinv8 s8 v33
  store_step with Store.apply_rep s9 v34 a2 _ _ hinv9 h64 h_v34 h_a2 (by ns_tac) (by ns_tac) as ⟨v35, s10, hinv10, h_v35⟩ growing hG carrying h_v31 dropping h_a2 h_v34 hinv9 s9 v34
  store_step with Store.apply_rep s10 v31 v35 _ _ hinv10 h64 h_v31 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s11, hinv11, h_v36⟩ growing hG carrying dropping h_v31 h_v35 hinv10 s10 v31 v35
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s11 1#u32 (-1) (by rfl) hinv11 h64 as ⟨v37, s12, hinv12, h_v37⟩ growing hG carrying h_v36 dropping hinv11 s11
  store_step with Store.apply_rep s12 v36 v37 _ _ hinv12 h64 h_v36 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s13, hinv13, h_v38⟩ growing hG carrying dropping h_v36 h_v37 hinv12 s12 v36 v37
  case_done hinv13 hG with h_v38 in EoCases.__eo_prog_str_indexof_no_contains.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28

/-- logos's `__eo_prog_str_indexof_no_contains` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_no_contains x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_no_contains.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_no_contains
  unfold EoCases.__eo_prog_str_indexof_no_contains.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_no_contains x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_no_contains.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_no_contains x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_oob.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_oob.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_oob.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_oob.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2eindexof.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a1 h_a2 h_v21 dropping h_a0 h_v22 hinv6 s6 v22
  store_step with Store.apply_rep s7 v23 a1 _ _ hinv7 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a2 h_v21 dropping h_a1 h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a2 _ _ hinv8 h64 h_v24 h_a2 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_v21 dropping h_a2 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v21 v25 _ _ hinv9 h64 h_v21 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying dropping h_v21 h_v25 hinv9 s9 v21 v25
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_v26 dropping hinv10 s10
  store_step with Store.apply_rep s11 v26 v27 _ _ hinv11 h64 h_v26 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying dropping h_v26 h_v27 hinv11 s11 v26 v27
  case_done hinv12 hG with h_v28 in EoCases.__eo_prog_str_indexof_oob.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_str_indexof_oob` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2doob.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_oob x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_oob.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_oob
  unfold EoCases.__eo_prog_str_indexof_oob.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2doob_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2doob s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_oob x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2doob.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2doob
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_oob.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2doob_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2doob.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2doob
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2doob s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_oob x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2doob_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_oob2.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_oob2.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v14 dropping h_v13 h_v15 hinv2 s2 v13 v15
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v11 h_v14 h_v16 hinv3 s3 v11 v14 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_oob2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v17 h_v4 hinv4 s4 v17 v4
  store_step with CtorSpec.eo_str_2eindexof.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a1 h_a2 h_v18 dropping h_a0 h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a2 h_v18 dropping h_a1 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a2 _ _ hinv8 h64 h_v21 h_a2 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_v18 dropping h_a2 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying dropping h_v18 h_v22 hinv9 s9 v18 v22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_v23 dropping hinv10 s10
  store_step with Store.apply_rep s11 v23 v24 _ _ hinv11 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying dropping h_v23 h_v24 hinv11 s11 v23 v24
  case_done hinv12 hG with h_v25 in EoCases.__eo_prog_str_indexof_oob2.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- logos's `__eo_prog_str_indexof_oob2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2doob2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_indexof_oob2 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_oob2.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_oob2
  unfold EoCases.__eo_prog_str_indexof_oob2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2doob2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2doob2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_oob2 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2doob2.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2doob2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_oob2.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2doob2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2doob2.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dindexof_2doob2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2doob2 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_oob2 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2doob2_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_prefix_concat.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_prefix_concat.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2eindexof.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s5 e_v5 (by rw [he_v5]; rfl) h_v4 h_a1 h_a2 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v3 dropping h_a2 h_v4 he_v5 hinv5 e_v5 s5 v4
  store_step with Store.apply_mk_rep s6 v3 v5 _ _ hinv6 h64 h_v3 h_v5 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 h_v5 hinv6 s6 v3 v5
  store_step with Store.apply_mk_rep s7 v1 v6 _ _ hinv7 h64 h_v1 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v6 hinv7 s7 v1 v6
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v0 h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v0 h_v7 dropping h_a1 h_v9 hinv10 s10 v9
  store_step with Store.apply_mk_rep s11 v7 v10 _ _ hinv11 h64 h_v7 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v0 dropping h_v10 h_v7 hinv11 s11 v10 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v0 h_v11 dropping hinv12 s12
  store_step with Store.apply_mk_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v0 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_mk_rep s14 v0 v13 _ _ hinv14 h64 h_v0 h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v0 h_v13 hinv14 s14 v0 v13
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by rfl) hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v14 dropping hinv15 s15
  store_step with Store.apply_mk_rep s16 v14 v15 _ _ hinv16 h64 h_v14 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v14 h_v15 hinv16 s16 v14 v15
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_str_indexof_prefix_concat.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_indexof_prefix_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_indexof_prefix_concat x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_prefix_concat.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_prefix_concat
  unfold EoCases.__eo_prog_str_indexof_prefix_concat.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_prefix_concat x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_prefix_concat.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_prefix_concat x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_re_emp_re.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_re_emp_re.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 h_v11 h_v14 dropping h_v13 h_v15 hinv2 s2 v13 v15
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_v4 dropping h_v11 h_v14 h_v16 hinv3 s3 v11 v14 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 h_v24 h_v25 dropping h_a4 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 h_v29 h_v35 h_v36 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_same v36 a0 with h_v36 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_same v29 a2 with h_v29 h_a2 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v38, s8, hinv8, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_v22 dropping h_v29 h_v35 h_v36 h_v37 hinv7 s7 v29 v35 v36 v37
  pat_same v22 v38 with h_v22 h_v38 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v40, x_v40, h_v40⟩ else hinv8 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v40 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v47, s9, hinv9, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_v43 h_v45 h_v46 dropping h_a5 h_v22 h_v38 h_v40 h_v42 hinv8 s8 v22 v38 v40 v42
  pat_same v45 v47 with h_v45 h_v47 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_unapply h_v49 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_v43 h_v50 h_v52 h_v53 dropping h_v45 h_v46 h_v47 h_v49 hinv9 s9 v45 v46 v47 v49
  pat_same v52 v54 with h_v52 h_v54 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  pat_same v53 a2 with h_v53 h_a2 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_v43 h_v50 dropping h_v52 h_v53 h_v54 hinv10 s10 v52 v53 v54
  pat_same v50 v55 with h_v50 h_v55 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with Store.literal_boolean_spec s11 true hinv11 h64 as ⟨v56, s12, hinv12, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_v43 dropping h_v50 h_v55 hinv11 s11 v50 v55
  pat_same v43 v56 with h_v43 h_v56 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v57, s13, hinv13, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v43 h_v56 hinv12 s12 v43 v56
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s13 hinv13 h64 as ⟨v58, s14, hinv14, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_v57 dropping hinv13 s13
  store_step with Store.apply_rep s14 v58 a0 _ _ hinv14 h64 h_v58 h_a0 (by ns_tac) (by ns_tac) as ⟨v59, s15, hinv15, h_v59⟩ growing hG carrying h_a1 h_a2 h_v57 dropping h_a0 h_v58 hinv14 s14 v58
  store_step with Store.apply_rep s15 v59 a1 _ _ hinv15 h64 h_v59 h_a1 (by ns_tac) (by ns_tac) as ⟨v60, s16, hinv16, h_v60⟩ growing hG carrying h_a2 h_v57 dropping h_a1 h_v59 hinv15 s15 v59
  store_step with Store.apply_rep s16 v60 a2 _ _ hinv16 h64 h_v60 h_a2 (by ns_tac) (by ns_tac) as ⟨v61, s17, hinv17, h_v61⟩ growing hG carrying h_a2 h_v57 dropping h_v60 hinv16 s16 v60
  store_step with Store.apply_rep s17 v57 v61 _ _ hinv17 h64 h_v57 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s18, hinv18, h_v62⟩ growing hG carrying h_a2 dropping h_v57 h_v61 hinv17 s17 v57 v61
  store_step with Store.apply_rep s18 v62 a2 _ _ hinv18 h64 h_v62 h_a2 (by ns_tac) (by ns_tac) as ⟨v63, s19, hinv19, h_v63⟩ growing hG carrying dropping h_a2 h_v62 hinv18 s18 v62
  case_done hinv19 hG with h_v63 in EoCases.__eo_prog_str_indexof_re_emp_re.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v42 hn_v43 hn_v45 hn_v46 hn_v49 hn_v50 hn_v52 hn_v53

/-- logos's `__eo_prog_str_indexof_re_emp_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_indexof_re_emp_re x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_re_emp_re.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_re_emp_re
  unfold EoCases.__eo_prog_str_indexof_re_emp_re.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_re_emp_re x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_indexof_re_emp_re.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_re_emp_re x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2010000 in
theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_re_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_re_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  simp only [ite_true]
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 h_v15 dropping h_v11 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v11 v4 v5 v6 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_indexof_re_eval.case_0
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_len s2 e_v17 (by rw [he_v17]; rfl) h_v15 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v14 h_v16 he_v17 hinv2 e_v17 s2 v14 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_gt s3 e_v18 (by rw [he_v18]; rfl) h_v9 h_v17 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v17 he_v18 hinv3 e_v18 s3 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_is_neg s4 e_v19 (by rw [he_v19]; rfl) h_v9 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v18 dropping he_v19 hinv4 e_v19 s4
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_or s5 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v18 h_v19 he_v20 hinv5 e_v20 s5 v18 v19
  have h_ite_v73 := (show if_5_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s6 v20 v15 v9 v12 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_5_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
    · ite_branch hbv_21
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by rfl) hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v20 v20
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_21 h_v21)
    · ite_branch hbv_21
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_len s6 e_v22 (by rw [he_v22]; rfl) h_v15 hinv6 h64 as ⟨v22, s7, hinv7, h_v22⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v20 he_v22 e_v22 v20
      step as ⟨e_v23, he_v23⟩
      store_step with Store.builtin_spec_extract s7 e_v23 (by rw [he_v23]; rfl) h_v15 h_v9 h_v22 hinv7 h64 as ⟨v23, s8, hinv8, h_v23⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v22 he_v23 e_v23 v22
      step as ⟨e_v24, he_v24⟩
      store_step with Store.builtin_spec_is_str s8 e_v24 (by rw [he_v24]; rfl) h_v23 hinv8 h64 as ⟨v24, s9, hinv9, h_v24⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v23 he_v24 e_v24 v23
      store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v25, s10, hinv10, h_v25⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v24 dropping
      have h_req_v43 := (show requires_1_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s10 v24 v25 v15 v9 v12 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_1_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s10
        req_same v24 v25 with h_v24 h_v25 using hinv10 hG
        req_stuck h_v24 as hq_v24 using hinv10 hG
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v26, s11, hinv11, h_v26⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v24 h_v25 v24 v25
        step as ⟨e_v27, he_v27⟩
        store_step with Store.builtin_spec_len s11 e_v27 (by rw [he_v27]; rfl) h_v15 hinv11 h64 as ⟨v27, s12, hinv12, h_v27⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v26 dropping he_v27 e_v27
        step as ⟨e_v28, he_v28⟩
        store_step with Store.builtin_spec_extract s12 e_v28 (by rw [he_v28]; rfl) h_v15 h_v9 h_v27 hinv12 h64 as ⟨v28, s13, hinv13, h_v28⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v26 dropping h_v27 he_v28 e_v28 v27
        step as ⟨e_v29, he_v29⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s13 e_v29 (by rw [he_v29]; rfl) h_v26 h_v28 hinv13 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v29, s14, hinv14, h_v29⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v26 h_v28 he_v29 e_v29 v26 v28
        store_step with ih.eo__24str_5fflatten s14 v29 _ hinv14 h64 (hG.rem hrem) h_v29 as ⟨v30, s15, hinv15, h_v30⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v29 v29
        store_step with CtorSpec.eo_re_2e_2b_2b.constant s15 hinv15 h64 as ⟨v31, s16, hinv16, h_v31⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 dropping
        store_step with Store.apply_rep s16 v31 v12 _ _ hinv16 h64 h_v31 h_v12 (by ns_tac) (by ns_tac) as ⟨v32, s17, hinv17, h_v32⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 dropping h_v31 hinv16 s16 v31
        store_step with CtorSpec.eo_re_2e_2b_2b.constant s17 hinv17 h64 as ⟨v33, s18, hinv18, h_v33⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 dropping hinv17 s17
        store_step with CtorSpec.eo_re_2eall.constant s18 hinv18 h64 as ⟨v34, s19, hinv19, h_v34⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 h_v33 dropping hinv18 s18
        store_step with Store.apply_rep s19 v33 v34 _ _ hinv19 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s20, hinv20, h_v35⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 dropping h_v33 h_v34 hinv19 s19 v33 v34
        store_step with CtorSpec.eo_str_2eto_5fre.constant s20 hinv20 h64 as ⟨v36, s21, hinv21, h_v36⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 h_v35 dropping hinv20 s20
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s21 _ _ rfl hinv21 h64 as ⟨v37, s22, hinv22, h_v37⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 h_v35 h_v36 dropping hinv21 s21
        store_step with Store.apply_rep s22 v36 v37 _ _ hinv22 h64 h_v36 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s23, hinv23, h_v38⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 h_v35 dropping h_v36 h_v37 hinv22 s22 v36 v37
        store_step with Store.apply_rep s23 v35 v38 _ _ hinv23 h64 h_v35 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s24, hinv24, h_v39⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v32 dropping h_v35 h_v38 hinv23 s23 v35 v38
        store_step with Store.apply_rep s24 v32 v39 _ _ hinv24 h64 h_v32 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s25, hinv25, h_v40⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 dropping h_v32 h_v39 hinv24 s24 v32 v39
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by rfl) hinv25 h64 as ⟨v41, s26, hinv26, h_v41⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v30 h_v40 dropping hinv25 s25
        store_step with ih.eo__24str_5ffirst_5fmatch_5frec s26 v30 v12 v40 v41 _ _ _ _ hinv26 h64 (hG.rem hrem) h_v30 h_v12 h_v40 h_v41 as ⟨v42, s27, hinv27, h_v42⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v30 h_v40 h_v41 hinv26 s26 v30 v40 v41
        req_done hinv27 hG with h_v42 using hq_v24)
      store_step with h_req_v43 as ⟨v43, s28, hinv28, h_v43⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_req_v43 h_v24 h_v25 v24 v25
      store_step with ih.eo__24pair_5ffirst s28 v43 _ hinv28 h64 (hG.rem hrem) h_v43 as ⟨v44, s29, hinv29, h_v44⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v43 hinv28 s28 v43
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s29 1#u32 (-1) (by rfl) hinv29 h64 as ⟨v45, s30, hinv30, h_v45⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v44 dropping hinv29 s29
      step as ⟨e_v46, he_v46⟩
      store_step with Store.builtin_spec_eq s30 e_v46 (by rw [he_v46]; rfl) h_v44 h_v45 hinv30 h64 as ⟨v46, s31, hinv31, h_v46⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v44 h_v45 he_v46 hinv30 e_v46 s30 v44 v45
      have h_ite_v72 := (show if_4_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s31 v46 v15 v9 v12 ⦃ r s' => s'.Inv ∧ s31.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_4_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s31
        rcases Store.boolean_value_term h_v46 with ⟨hx_47, hbv_47⟩ | ⟨hx_47, hbv_47⟩ | ⟨hx_47, hbv_47⟩
        · ite_branch hbv_47
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s31 1#u32 (-1) (by rfl) hinv31 h64 as ⟨v47, s32, hinv32, h_v47⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v46 v46
          ite_done hinv32 hG with (eo_ite_true_rep _ hx_47 h_v47)
        · ite_branch hbv_47
          step as ⟨e_v48, he_v48⟩
          store_step with Store.builtin_spec_len s31 e_v48 (by rw [he_v48]; rfl) h_v15 hinv31 h64 as ⟨v48, s32, hinv32, h_v48⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v46 he_v48 e_v48 v46
          step as ⟨e_v49, he_v49⟩
          store_step with Store.builtin_spec_extract s32 e_v49 (by rw [he_v49]; rfl) h_v15 h_v9 h_v48 hinv32 h64 as ⟨v49, s33, hinv33, h_v49⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v48 he_v49 e_v49 v48
          step as ⟨e_v50, he_v50⟩
          store_step with Store.builtin_spec_is_str s33 e_v50 (by rw [he_v50]; rfl) h_v49 hinv33 h64 as ⟨v50, s34, hinv34, h_v50⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v49 he_v50 hinv33 e_v50 s33 v49
          store_step with Store.literal_boolean_spec s34 true hinv34 h64 as ⟨v51, s35, hinv35, h_v51⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v50 dropping hinv34 s34
          have h_req_v69 := (show requires_3_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s35 v50 v51 v15 v9 v12 ⦃ r s' => s'.Inv ∧ s35.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold requires_3_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s35
            req_same v50 v51 with h_v50 h_v51 using hinv35 hG
            req_stuck h_v50 as hq_v50 using hinv35 hG
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v52, s36, hinv36, h_v52⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v50 h_v51 hinv35 s35 v50 v51
            step as ⟨e_v53, he_v53⟩
            store_step with Store.builtin_spec_len s36 e_v53 (by rw [he_v53]; rfl) h_v15 hinv36 h64 as ⟨v53, s37, hinv37, h_v53⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v52 dropping he_v53 hinv36 e_v53 s36
            step as ⟨e_v54, he_v54⟩
            store_step with Store.builtin_spec_extract s37 e_v54 (by rw [he_v54]; rfl) h_v15 h_v9 h_v53 hinv37 h64 as ⟨v54, s38, hinv38, h_v54⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v52 dropping h_v53 he_v54 hinv37 e_v54 s37 v53
            step as ⟨e_v55, he_v55⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s38 e_v55 (by rw [he_v55]; rfl) h_v52 h_v54 hinv38 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v55, s39, hinv39, h_v55⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v52 h_v54 he_v55 hinv38 e_v55 s38 v52 v54
            store_step with ih.eo__24str_5fflatten s39 v55 _ hinv39 h64 (hG.rem hrem) h_v55 as ⟨v56, s40, hinv40, h_v56⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v55 hinv39 s39 v55
            store_step with CtorSpec.eo_re_2e_2b_2b.constant s40 hinv40 h64 as ⟨v57, s41, hinv41, h_v57⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 dropping hinv40 s40
            store_step with Store.apply_rep s41 v57 v12 _ _ hinv41 h64 h_v57 h_v12 (by ns_tac) (by ns_tac) as ⟨v58, s42, hinv42, h_v58⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 dropping h_v57 hinv41 s41 v57
            store_step with CtorSpec.eo_re_2e_2b_2b.constant s42 hinv42 h64 as ⟨v59, s43, hinv43, h_v59⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 dropping hinv42 s42
            store_step with CtorSpec.eo_re_2eall.constant s43 hinv43 h64 as ⟨v60, s44, hinv44, h_v60⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 h_v59 dropping hinv43 s43
            store_step with Store.apply_rep s44 v59 v60 _ _ hinv44 h64 h_v59 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s45, hinv45, h_v61⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 dropping h_v59 h_v60 hinv44 s44 v59 v60
            store_step with CtorSpec.eo_str_2eto_5fre.constant s45 hinv45 h64 as ⟨v62, s46, hinv46, h_v62⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 h_v61 dropping hinv45 s45
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s46 _ _ rfl hinv46 h64 as ⟨v63, s47, hinv47, h_v63⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 h_v61 h_v62 dropping hinv46 s46
            store_step with Store.apply_rep s47 v62 v63 _ _ hinv47 h64 h_v62 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s48, hinv48, h_v64⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 h_v61 dropping h_v62 h_v63 hinv47 s47 v62 v63
            store_step with Store.apply_rep s48 v61 v64 _ _ hinv48 h64 h_v61 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s49, hinv49, h_v65⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v58 dropping h_v61 h_v64 hinv48 s48 v61 v64
            store_step with Store.apply_rep s49 v58 v65 _ _ hinv49 h64 h_v58 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s50, hinv50, h_v66⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 dropping h_v58 h_v65 hinv49 s49 v58 v65
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by rfl) hinv50 h64 as ⟨v67, s51, hinv51, h_v67⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v56 h_v66 dropping hinv50 s50
            store_step with ih.eo__24str_5ffirst_5fmatch_5frec s51 v56 v12 v66 v67 _ _ _ _ hinv51 h64 (hG.rem hrem) h_v56 h_v12 h_v66 h_v67 as ⟨v68, s52, hinv52, h_v68⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v56 h_v66 h_v67 hinv51 s51 v56 v66 v67
            req_done hinv52 hG with h_v68 using hq_v50)
          store_step with h_req_v69 as ⟨v69, s53, hinv53, h_v69⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_req_v69 h_v50 h_v51 hinv35 s35 v50 v51
          store_step with ih.eo__24pair_5ffirst s53 v69 _ hinv53 h64 (hG.rem hrem) h_v69 as ⟨v70, s54, hinv54, h_v70⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v69 hinv53 s53 v69
          step as ⟨e_v71, he_v71⟩
          store_step with Store.builtin_spec_add s54 e_v71 (by rw [he_v71]; rfl) h_v9 h_v70 hinv54 h64 as ⟨v71, s55, hinv55, h_v71⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v70 he_v71 hinv54 e_v71 s54 v70
          ite_done hinv55 hG with (eo_ite_false_rep _ hx_47 h_v71)
        · ite_branch hbv_47
          ite_stuck hinv31 hG with hx_47)
      store_step with h_ite_v72 as ⟨v72, s32, hinv32, h_v72⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_ite_v72 h_v46 hinv31 s31 v46
      ite_done hinv32 hG with (eo_ite_false_rep _ hx_21 h_v72)
    · ite_branch hbv_21
      ite_stuck hinv6 hG with hx_21)
  store_step with h_ite_v73 as ⟨v73, s7, hinv7, h_v73⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_ite_v73 h_v20 hinv6 s6 v20
  have h_req_v81 := (show requires_6_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s7 v73 v2 v15 v12 v9 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_6_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    req_same v73 v2 with h_v73 h_v2 using hinv7 hG
    req_stuck h_v73 as hq_v73 using hinv7 hG
    store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v74, s8, hinv8, h_v74⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v73 hinv7 s7 v73
    store_step with CtorSpec.eo_str_2eindexof_5fre.constant s8 hinv8 h64 as ⟨v75, s9, hinv9, h_v75⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v74 dropping hinv8 s8
    store_step with Store.apply_rep s9 v75 v15 _ _ hinv9 h64 h_v75 h_v15 (by ns_tac) (by ns_tac) as ⟨v76, s10, hinv10, h_v76⟩ growing hG carrying h_v2 h_v9 h_v12 h_v74 dropping h_v15 h_v75 hinv9 s9 v15 v75
    store_step with Store.apply_rep s10 v76 v12 _ _ hinv10 h64 h_v76 h_v12 (by ns_tac) (by ns_tac) as ⟨v77, s11, hinv11, h_v77⟩ growing hG carrying h_v2 h_v9 h_v74 dropping h_v12 h_v76 hinv10 s10 v12 v76
    store_step with Store.apply_rep s11 v77 v9 _ _ hinv11 h64 h_v77 h_v9 (by ns_tac) (by ns_tac) as ⟨v78, s12, hinv12, h_v78⟩ growing hG carrying h_v2 h_v74 dropping h_v77 h_v9 hinv11 s11 v77 v9
    store_step with Store.apply_rep s12 v74 v78 _ _ hinv12 h64 h_v74 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s13, hinv13, h_v79⟩ growing hG carrying h_v2 dropping h_v74 h_v78 hinv12 s12 v74 v78
    store_step with Store.apply_rep s13 v79 v2 _ _ hinv13 h64 h_v79 h_v2 (by ns_tac) (by ns_tac) as ⟨v80, s14, hinv14, h_v80⟩ growing hG carrying dropping h_v2 h_v79 hinv13 s13 v2 v79
    req_done hinv14 hG with h_v80 using hq_v73)
  store_step with h_req_v81 as ⟨v81, s15, hinv15, h_v81⟩ growing hG carrying dropping h_req_v81 h_v12 h_v15 h_v2 h_v73 h_v9 hinv7 s7 v12 v15 v2 v73 v9
  case_done hinv15 hG with h_v81 in EoCases.__eo_prog_str_indexof_re_eval.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15

/-- logos's `__eo_prog_str_indexof_re_eval` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_indexof_re_eval x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_re_eval.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_re_eval
  unfold EoCases.__eo_prog_str_indexof_re_eval.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_re_eval x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_indexof_re_eval.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_re_eval x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_indexof_re_none.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_indexof_re_none.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_re_2enone.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v0 dropping h_a1 h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v0 h_v5 hinv6 s6 v0 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s7 1#u32 (-1) (by rfl) hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v6 v7 _ _ hinv8 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v6 h_v7 hinv8 s8 v6 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_str_indexof_re_none.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_indexof_re_none` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_indexof_re_none x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_indexof_re_none.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_indexof_re_none
  unfold EoCases.__eo_prog_str_indexof_re_none.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_indexof_re_none x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_indexof_re_none.case_0

theorem eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_indexof_re_none x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
