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

theorem case_0_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5farith_5fmult_5fsign_5fsgn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_arith_mult_sign_sgn.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_arith_mult_sign_sgn.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5farith_5fmult_5fsign_5fsgn
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_a2 h_v2 h_v13 h_v15 h_v16 dropping h_v10 h_v12 h_v8 h_v9 hinv2 s2 v10 v12 v8 v9
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_a2 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v19 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  store_step with CtorSpec.eo__2a.constant s3 hinv3 h64 as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v13 h_v16 h_v20 h_v22 h_v23 dropping h_a2 h_v15 h_v17 h_v19 hinv3 s3 v15 v17 v19
  pat_same v22 v24 with h_v22 h_v24 using hinv4 else hinv4 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_same v23 v16 with h_v23 h_v16 using hinv4 else hinv4 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v20 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv4 else hinv4 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_unapply h_v26 as ⟨v29, v30, x_v29, x_v30, h_v29, h_v30, hn_v29, hn_v30⟩ using hinv4 else hinv4 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  store_step with CtorSpec.eo__2a.constant s4 hinv4 h64 as ⟨v31, s5, hinv5, h_v31⟩ growing hG carrying h_a0 h_v2 h_v13 h_v16 h_v27 h_v29 h_v30 dropping h_v20 h_v22 h_v23 h_v24 h_v26 hinv4 s4 v20 v22 v23 v24 v26
  pat_same v29 v31 with h_v29 h_v31 using hinv5 else hinv5 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  pat_same v30 v16 with h_v30 h_v16 using hinv5 else hinv5 hG in EoCases.__mk_arith_mult_sign_sgn.case_0
  step as ⟨e_v32, he_v32⟩
  store_step with Store.builtin_spec_to_q s5 e_v32 (by rw [he_v32]; rfl) h_v13 hinv5 h64 as ⟨v32, s6, hinv6, h_v32⟩ growing hG carrying h_a0 h_v2 h_v16 h_v27 dropping h_v13 h_v29 h_v30 h_v31 he_v32 hinv5 e_v32 s5 v13 v29 v30 v31
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s6 _ hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_v2 h_v16 h_v27 h_v32 dropping hinv6 s6
  replace h_v34 := Represents.rep_of_eq h_v34 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  have h_req_v37 := (show requires_0_eo__24mk_5farith_5fmult_5fsign_5fsgn s7 v32 v34 v16 v27 a0 v2 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24mk_5farith_5fmult_5fsign_5fsgn
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    req_same v32 v34 with h_v32 h_v34 using hinv7 hG
    req_stuck h_v32 as hq_v32 using hinv7 hG
    store_step with ih.eo__24strip_5feven_5fexponent s7 v16 v27 _ _ hinv7 h64 (hG.rem hrem) h_v16 h_v27 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_v2 dropping h_v16 h_v27 h_v32 h_v34 hinv7 s7 v16 v27 v32 v34
    store_step with ih.eo__24mk_5farith_5fmult_5fsign_5fsgn s8 a0 v2 v35 _ _ _ hinv8 h64 (hG.rem hrem) h_a0 h_v2 h_v35 as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying dropping h_a0 h_v2 h_v35 hinv8 s8 v2 v35
    req_done hinv9 hG with h_v36 using hq_v32)
  store_step with h_req_v37 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying dropping h_req_v37 h_v16 h_v2 h_v27 h_v32 h_v34 hinv7 s7 v16 v2 v27 v32 v34
  case_done hinv10 hG with h_v37 in EoCases.__mk_arith_mult_sign_sgn.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v12 hn_v13 hn_v15 hn_v16 hn_v19 hn_v20 hn_v22 hn_v23 hn_v26 hn_v27 hn_v29 hn_v30

theorem case_1_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5farith_5fmult_5fsign_5fsgn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_arith_mult_sign_sgn.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_arith_mult_sign_sgn.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5farith_5fmult_5fsign_5fsgn
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  pat_unapply h_a2 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  store_step with CtorSpec.eo__2a.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v9 h_v12 h_v16 h_v18 h_v19 dropping h_a2 h_v11 h_v13 h_v15 hinv2 s2 v11 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  pat_same v19 v12 with h_v19 h_v12 using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_1
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_to_q s3 e_v21 (by rw [he_v21]; rfl) h_v9 hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v12 h_v16 dropping h_v18 h_v19 h_v20 h_v9 he_v21 hinv3 e_v21 s3 v18 v19 v20 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s4 _ hinv4 h64 as ⟨v23, s5, hinv5, h_v23⟩ growing hG carrying h_a0 h_v2 h_v12 h_v16 h_v21 dropping hinv4 s4
  replace h_v23 := Represents.rep_of_eq h_v23 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  have h_req_v26 := (show requires_2_eo__24mk_5farith_5fmult_5fsign_5fsgn s5 v21 v23 v12 v16 a0 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_2_eo__24mk_5farith_5fmult_5fsign_5fsgn
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v21 v23 with h_v21 h_v23 using hinv5 hG
    req_stuck h_v21 as hq_v21 using hinv5 hG
    store_step with ih.eo__24strip_5feven_5fexponent s5 v12 v16 _ _ hinv5 h64 (hG.rem hrem) h_v12 h_v16 as ⟨v24, s6, hinv6, h_v24⟩ growing hG carrying h_a0 h_v2 dropping h_v12 h_v16 h_v21 h_v23 hinv5 s5 v12 v16 v21 v23
    store_step with ih.eo__24mk_5farith_5fmult_5fsign_5fsgn s6 a0 v2 v24 _ _ _ hinv6 h64 (hG.rem hrem) h_a0 h_v2 h_v24 as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying dropping h_a0 h_v2 h_v24 hinv6 s6 v2 v24
    req_done hinv7 hG with h_v25 using hq_v21)
  store_step with h_req_v26 as ⟨v26, s8, hinv8, h_v26⟩ growing hG carrying dropping h_req_v26 h_v12 h_v16 h_v2 h_v21 h_v23 hinv5 s5 v12 v16 v2 v21 v23
  case_done hinv8 hG with h_v26 in EoCases.__mk_arith_mult_sign_sgn.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19

theorem case_2_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24mk_5farith_5fmult_5fsign_5fsgn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_arith_mult_sign_sgn.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_arith_mult_sign_sgn.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24mk_5farith_5fmult_5fsign_5fsgn
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  pat_unapply h_a2 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  store_step with CtorSpec.eo__2a.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v9 h_v12 h_v16 h_v18 h_v19 dropping h_a2 h_v11 h_v13 h_v15 hinv2 s2 v11 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  pat_same v19 v12 with h_v19 h_v12 using hinv3 else hinv3 hG in EoCases.__mk_arith_mult_sign_sgn.case_2
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_to_q s3 e_v21 (by rw [he_v21]; rfl) h_v9 hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v12 h_v16 dropping h_v18 h_v19 h_v20 h_v9 he_v21 hinv3 e_v21 s3 v18 v19 v20 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s4 _ hinv4 h64 as ⟨v23, s5, hinv5, h_v23⟩ growing hG carrying h_a0 h_v2 h_v12 h_v16 h_v21 dropping hinv4 s4
  replace h_v23 := Represents.rep_of_eq h_v23 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  have h_req_v27 := (show requires_4_eo__24mk_5farith_5fmult_5fsign_5fsgn s5 v21 v23 a0 v12 v16 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_4_eo__24mk_5farith_5fmult_5fsign_5fsgn
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v21 v23 with h_v21 h_v23 using hinv5 hG
    req_stuck h_v21 as hq_v21 using hinv5 hG
    step as ⟨e_v24, he_v24⟩
    store_step with Store.builtin_spec_not s5 e_v24 (by rw [he_v24]; rfl) h_a0 hinv5 h64 as ⟨v24, s6, hinv6, h_v24⟩ growing hG carrying h_v2 h_v12 h_v16 dropping h_a0 h_v21 h_v23 he_v24 hinv5 e_v24 s5 v21 v23
    store_step with ih.eo__24strip_5feven_5fexponent s6 v12 v16 _ _ hinv6 h64 (hG.rem hrem) h_v12 h_v16 as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying h_v2 h_v24 dropping h_v12 h_v16 hinv6 s6 v12 v16
    store_step with ih.eo__24mk_5farith_5fmult_5fsign_5fsgn s7 v24 v2 v25 _ _ _ hinv7 h64 (hG.rem hrem) h_v24 h_v2 h_v25 as ⟨v26, s8, hinv8, h_v26⟩ growing hG carrying dropping h_v2 h_v24 h_v25 hinv7 s7 v2 v24 v25
    req_done hinv8 hG with h_v26 using hq_v21)
  store_step with h_req_v27 as ⟨v27, s9, hinv9, h_v27⟩ growing hG carrying dropping h_req_v27 h_v12 h_v16 h_v2 h_v21 h_v23 hinv5 s5 v12 v16 v2 v21 v23
  case_done hinv9 hG with h_v27 in EoCases.__mk_arith_mult_sign_sgn.case_2 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19

theorem case_3_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_3_eo__24mk_5farith_5fmult_5fsign_5fsgn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_arith_mult_sign_sgn.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_arith_mult_sign_sgn.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24mk_5farith_5fmult_5fsign_5fsgn
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_arith_mult_sign_sgn.case_3
  step as ⟨e_v1, he_v1⟩
  store_step with Store.builtin_spec_to_q s1 e_v1 (by rw [he_v1]; rfl) h_a2 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_a1 h_a2 h_v0 he_v1 hinv1 e_v1 s1 v0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s2 _ hinv2 h64 as ⟨v3, s3, hinv3, h_v3⟩ growing hG carrying h_a0 h_v1 dropping hinv2 s2
  replace h_v3 := Represents.rep_of_eq h_v3 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
  have h_req_v4 := (show requires_6_eo__24mk_5farith_5fmult_5fsign_5fsgn s3 v1 v3 a0 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_6_eo__24mk_5farith_5fmult_5fsign_5fsgn
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v1 v3 with h_v1 h_v3 using hinv3 hG
    req_stuck h_v1 as hq_v1 using hinv3 hG
    req_done hinv3 hG with h_a0 using hq_v1)
  store_step with h_req_v4 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying dropping h_req_v4 h_v1 h_v3 hinv3 s3 v1 v3
  case_done hinv4 hG with h_v4 in EoCases.__mk_arith_mult_sign_sgn.case_3 using hn_a0 hn_a1 hn_a2

/-- logos's fall-through helpers of `__mk_arith_mult_sign_sgn`, each the program's cases from its first on. -/
theorem eo__24mk_5farith_5fmult_5fsign_5fsgn.helper_3 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_3___mk_arith_mult_sign_sgn x_a0 x_a1 x_a2 =
      firstSome [EoCases.__mk_arith_mult_sign_sgn.case_3 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_3___mk_arith_mult_sign_sgn
  unfold EoCases.__mk_arith_mult_sign_sgn.case_3
  logos_eq_deep

theorem eo__24mk_5farith_5fmult_5fsign_5fsgn.helper_2 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_2___mk_arith_mult_sign_sgn x_a0 x_a1 x_a2 =
      firstSome [EoCases.__mk_arith_mult_sign_sgn.case_2 x_a0 x_a1 x_a2, EoCases.__mk_arith_mult_sign_sgn.case_3 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24mk_5farith_5fmult_5fsign_5fsgn.helper_3
  conv => lhs; unfold Eo.__eo_l_2___mk_arith_mult_sign_sgn
  unfold EoCases.__mk_arith_mult_sign_sgn.case_2
  logos_eq_deep

theorem eo__24mk_5farith_5fmult_5fsign_5fsgn.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___mk_arith_mult_sign_sgn x_a0 x_a1 x_a2 =
      firstSome [EoCases.__mk_arith_mult_sign_sgn.case_1 x_a0 x_a1 x_a2, EoCases.__mk_arith_mult_sign_sgn.case_2 x_a0 x_a1 x_a2, EoCases.__mk_arith_mult_sign_sgn.case_3 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24mk_5farith_5fmult_5fsign_5fsgn.helper_2
  conv => lhs; unfold Eo.__eo_l_1___mk_arith_mult_sign_sgn
  unfold EoCases.__mk_arith_mult_sign_sgn.case_1
  logos_eq_deep

/-- logos's `__mk_arith_mult_sign_sgn` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5farith_5fmult_5fsign_5fsgn.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_arith_mult_sign_sgn x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_arith_mult_sign_sgn.case_0 x_a0 x_a1 x_a2, EoCases.__mk_arith_mult_sign_sgn.case_1 x_a0 x_a1 x_a2, EoCases.__mk_arith_mult_sign_sgn.case_2 x_a0 x_a1 x_a2, EoCases.__mk_arith_mult_sign_sgn.case_3 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_arith_mult_sign_sgn
  unfold EoCases.__mk_arith_mult_sign_sgn.case_0
  have hn := eo__24mk_5farith_5fmult_5fsign_5fsgn.helper_1
  logos_eq_deep

theorem body_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5farith_5fmult_5fsign_5fsgn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_arith_mult_sign_sgn x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5farith_5fmult_5fsign_5fsgn.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5farith_5fmult_5fsign_5fsgn
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  case_step with case_3_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2
  body_stuck hinv4 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 hc3 in EoCases.__mk_arith_mult_sign_sgn.case_0 EoCases.__mk_arith_mult_sign_sgn.case_1 EoCases.__mk_arith_mult_sign_sgn.case_2 EoCases.__mk_arith_mult_sign_sgn.case_3

theorem eo__24mk_5farith_5fmult_5fsign_5fsgn_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5farith_5fmult_5fsign_5fsgn.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5farith_5fmult_5fsign_5fsgn
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 948#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5farith_5fmult_5fsign_5fsgn s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_arith_mult_sign_sgn x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_948 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_948 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5farith_5fmult_5fsign_5fsgn_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5farith_5fsum_5fub_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5farith_5fsum_5fub s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_arith_sum_ub.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_arith_sum_ub.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5farith_5fsum_5fub
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_arith_sum_ub.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_arith_sum_ub.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub.case_0
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  store_step with CtorSpec.eo_and.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 h_v13 dropping hinv2 s2
  store_step with Store.apply_rep s3 v11 v12 _ _ hinv3 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 h_v13 h_v14 dropping h_v11 hinv3 s3 v11
  store_step with Store.apply_rep s4 v15 v9 _ _ hinv4 h64 h_v15 h_v9 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v12 h_v13 h_v14 dropping h_v15 h_v9 hinv4 s4 v15 v9
  store_step with Store.apply_rep s5 v14 v16 _ _ hinv5 h64 h_v14 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v12 h_v13 dropping h_v14 h_v16 hinv5 s5 v14 v16
  store_step with Store.apply_rep s6 v17 v2 _ _ hinv6 h64 h_v17 h_v2 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v12 h_v13 dropping h_v17 h_v2 hinv6 s6 v17 v2
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s7 e_v19 (by rw [he_v19]; rfl) h_v13 h_v18 hinv7 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v12 dropping h_v13 h_v18 he_v19 hinv7 e_v19 s7 v13 v18
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v12 h_v19 dropping hinv8 s8
  store_step with ih.eo__24eo_5ftypeof s9 v12 _ hinv9 h64 (hG.rem hrem) h_v12 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_v12 h_v19 h_v20 dropping hinv9 s9
  store_step with ih.eo__24arith_5fmk_5fzero s10 v21 _ hinv10 h64 (hG.rem hrem) h_v21 as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying h_v12 h_v19 h_v20 dropping h_v21 hinv10 s10 v21
  store_step with Store.apply_mk_rep s11 v20 v22 _ _ hinv11 h64 h_v20 h_v22 as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying h_v12 h_v19 dropping h_v20 h_v22 hinv11 s11 v20 v22
  store_step with ih.eo__24eo_5ftypeof s12 v12 _ hinv12 h64 (hG.rem hrem) h_v12 as ⟨v24, s13, hinv13, h_v24⟩ growing hG carrying h_v19 h_v23 dropping h_v12 hinv12 s12 v12
  store_step with ih.eo__24arith_5fmk_5fzero s13 v24 _ hinv13 h64 (hG.rem hrem) h_v24 as ⟨v25, s14, hinv14, h_v25⟩ growing hG carrying h_v19 h_v23 dropping h_v24 hinv13 s13 v24
  store_step with Store.apply_mk_rep s14 v23 v25 _ _ hinv14 h64 h_v23 h_v25 as ⟨v26, s15, hinv15, h_v26⟩ growing hG carrying h_v19 dropping h_v23 h_v25 hinv14 s14 v23 v25
  store_step with ih.eo__24mk_5farith_5fsum_5fub_5frec s15 v19 v26 _ _ hinv15 h64 (hG.rem hrem) h_v19 h_v26 as ⟨v27, s16, hinv16, h_v27⟩ growing hG carrying dropping h_v19 h_v26 hinv15 s15 v19 v26
  case_done hinv16 hG with h_v27 in EoCases.__mk_arith_sum_ub.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- logos's `__mk_arith_sum_ub` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5farith_5fsum_5fub.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __mk_arith_sum_ub x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_arith_sum_ub.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __mk_arith_sum_ub
  unfold EoCases.__mk_arith_sum_ub.case_0
  logos_eq

theorem body_eo__24mk_5farith_5fsum_5fub_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24mk_5farith_5fsum_5fub s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_arith_sum_ub x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5farith_5fsum_5fub.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24mk_5farith_5fsum_5fub
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24mk_5farith_5fsum_5fub_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__mk_arith_sum_ub.case_0

theorem eo__24mk_5farith_5fsum_5fub_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5farith_5fsum_5fub.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24mk_5farith_5fsum_5fub
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5farith_5fsum_5fub s1 a0) (fun s' t => Represents.rep s' t (__mk_arith_sum_ub x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5farith_5fsum_5fub_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5farith_5fsum_5fub_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5farith_5fsum_5fub_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_arith_sum_ub_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__mk_arith_sum_ub_rec.case_0 x_a0 x_a1 = some (__mk_arith_sum_ub_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__mk_arith_sum_ub_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5farith_5fsum_5fub_5frec
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub_rec.case_0
  case_done hinv1 hG with h_a1 in EoCases.__mk_arith_sum_ub_rec.case_0 using hn_a0 hn_a1

theorem case_1_eo__24mk_5farith_5fsum_5fub_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5farith_5fsum_5fub_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_arith_sum_ub_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__mk_arith_sum_ub_rec.case_1 x_a0 x_a1 = some (__mk_arith_sum_ub_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__mk_arith_sum_ub_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5farith_5fsum_5fub_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_arith_sum_ub_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_arith_sum_ub_rec.case_1
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub_rec.case_1
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub_rec.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub_rec.case_1
  pat_unapply h_a1 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub_rec.case_1
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv1 else hinv1 hG in EoCases.__mk_arith_sum_ub_rec.case_1
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 h_v15 h_v17 h_v18 dropping h_a1 h_v14 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v14 v4 v5 v6 v8
  store_step with Store.apply_rep s2 v19 v12 _ _ hinv2 h64 h_v19 h_v12 (by ns_tac) (by ns_tac) as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v11 h_v15 h_v17 h_v18 dropping h_v12 h_v19 hinv2 s2 v12 v19
  store_step with Store.apply_rep s3 v20 v18 _ _ hinv3 h64 h_v20 h_v18 (by ns_tac) (by ns_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v9 h_v11 h_v15 h_v17 dropping h_v18 h_v20 hinv3 s3 v18 v20
  store_step with CtorSpec.eo__2b.constant s4 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v9 h_v11 h_v15 h_v17 h_v21 dropping hinv4 s4
  store_step with Store.apply_rep s5 v22 v9 _ _ hinv5 h64 h_v22 h_v9 (by ns_tac) (by ns_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v11 h_v15 h_v17 h_v21 dropping h_v22 h_v9 hinv5 s5 v22 v9
  store_step with Store.apply_rep s6 v23 v15 _ _ hinv6 h64 h_v23 h_v15 (by ns_tac) (by ns_tac) as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v11 h_v17 h_v21 dropping h_v15 h_v23 hinv6 s6 v15 v23
  store_step with ih.eo__24arith_5frel_5fsum s7 v11 v17 v21 v24 _ _ _ _ hinv7 h64 (hG.rem hrem) h_v11 h_v17 h_v21 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_v2 dropping h_v11 h_v17 h_v21 h_v24 hinv7 s7 v11 v17 v21 v24
  case_again hinv8 hG with h_v2 h_v25 in EoCases.__mk_arith_sum_ub_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15 hn_v17 hn_v18

/-- logos's `__mk_arith_sum_ub_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5farith_5fsum_5fub_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_arith_sum_ub_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_arith_sum_ub_rec.case_0 x_a0 x_a1, EoCases.__mk_arith_sum_ub_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_arith_sum_ub_rec
  unfold EoCases.__mk_arith_sum_ub_rec.case_0 EoCases.__mk_arith_sum_ub_rec.case_1
  logos_eq

theorem step_eo__24mk_5farith_5fsum_5fub_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24mk_5farith_5fsum_5fub_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__mk_arith_sum_ub_rec x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __mk_arith_sum_ub_rec x_a0 x_a1 = __mk_arith_sum_ub_rec y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5farith_5fsum_5fub_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24mk_5farith_5fsum_5fub_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24mk_5farith_5fsum_5fub_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24mk_5farith_5fsum_5fub_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_arith_sum_ub_rec.case_0 EoCases.__mk_arith_sum_ub_rec.case_1

theorem body_eo__24mk_5farith_5fsum_5fub_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5farith_5fsum_5fub_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_arith_sum_ub_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24mk_5farith_5fsum_5fub_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_arith_sum_ub_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24mk_5farith_5fsum_5fub_5frec body_eo__24mk_5farith_5fsum_5fub_5frec_loop
  step with step_eo__24mk_5farith_5fsum_5fub_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24mk_5farith_5fsum_5fub_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24mk_5farith_5fsum_5fub_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5farith_5fsum_5fub_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5farith_5fsum_5fub_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 950#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5farith_5fsum_5fub_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_arith_sum_ub_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_950 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_950 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5farith_5fsum_5fub_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5farith_5ftrichotomy_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5farith_5ftrichotomy s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_arith_trichotomy.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_arith_trichotomy.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5farith_5ftrichotomy
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_arith_trichotomy.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_arith_trichotomy.case_0
  pat_unapply h_a1 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__mk_arith_trichotomy.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__mk_arith_trichotomy.case_0
  pat_same v11 v5 with h_v11 h_v5 using hinv else hinv hG in EoCases.__mk_arith_trichotomy.case_0
  pat_same v8 v2 with h_v8 h_v2 using hinv else hinv hG in EoCases.__mk_arith_trichotomy.case_0
  store_step with ih.eo__24arith_5frel_5ftrichotomy s v4 v10 v5 v2 _ _ _ _ hinv h64 hrem h_v4 h_v10 h_v5 h_v2 as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying dropping h_a0 h_a1 h_v1 h_v10 h_v11 h_v2 h_v4 h_v5 h_v7 h_v8 v1 v10 v11 v2 v4 v5 v7 v8
  case_done hinv1 hG with h_v12 in EoCases.__mk_arith_trichotomy.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11

/-- logos's `__mk_arith_trichotomy` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5farith_5ftrichotomy.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_arith_trichotomy x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_arith_trichotomy.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_arith_trichotomy
  unfold EoCases.__mk_arith_trichotomy.case_0
  logos_eq

theorem body_eo__24mk_5farith_5ftrichotomy_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5farith_5ftrichotomy s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_arith_trichotomy x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5farith_5ftrichotomy.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5farith_5ftrichotomy
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5farith_5ftrichotomy_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__mk_arith_trichotomy.case_0

theorem eo__24mk_5farith_5ftrichotomy_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5farith_5ftrichotomy.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5farith_5ftrichotomy
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5farith_5ftrichotomy s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_arith_trichotomy x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5farith_5ftrichotomy_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fcong_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fcong_5frhs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_cong_rhs.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_cong_rhs.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fcong_5frhs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_cong_rhs.case_0
  pat_unapply h_a1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_cong_rhs.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__mk_cong_rhs.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v1 h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_a1 h_v4 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__mk_cong_rhs.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_cong_rhs.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__mk_cong_rhs.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v1 h_v2 h_v5 h_v12 h_v14 h_v15 dropping h_v11 h_v7 h_v8 h_v9 hinv1 s1 v11 v7 v8 v9
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__mk_cong_rhs.case_0
  pat_same v15 v2 with h_v15 h_v2 using hinv2 else hinv2 hG in EoCases.__mk_cong_rhs.case_0
  store_step with ih.eo__24mk_5fcong_5frhs s2 v1 v5 _ _ hinv2 h64 (hG.rem hrem) h_v1 h_v5 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v12 dropping h_v1 h_v14 h_v15 h_v16 h_v2 h_v5 hinv2 s2 v1 v14 v15 v16 v2 v5
  store_step with Store.apply_mk_rep s3 v17 v12 _ _ hinv3 h64 h_v17 h_v12 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_v12 h_v17 hinv3 s3 v12 v17
  case_done hinv4 hG with h_v18 in EoCases.__mk_cong_rhs.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v11 hn_v12 hn_v14 hn_v15

theorem case_1_eo__24mk_5fcong_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fcong_5frhs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_cong_rhs.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_cong_rhs.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fcong_5frhs
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_cong_rhs.case_1
  case_done hinv1 hG with h_a0 in EoCases.__mk_cong_rhs.case_1 using hn_a0 hn_a1

/-- logos's fall-through helpers of `__mk_cong_rhs`, each the program's cases from its first on. -/
theorem eo__24mk_5fcong_5frhs.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___mk_cong_rhs x_a0 x_a1 =
      firstSome [EoCases.__mk_cong_rhs.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___mk_cong_rhs
  unfold EoCases.__mk_cong_rhs.case_1
  logos_eq_deep

/-- logos's `__mk_cong_rhs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fcong_5frhs.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_cong_rhs x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_cong_rhs.case_0 x_a0 x_a1, EoCases.__mk_cong_rhs.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_cong_rhs
  unfold EoCases.__mk_cong_rhs.case_0
  have hn := eo__24mk_5fcong_5frhs.helper_1
  logos_eq_deep

theorem body_eo__24mk_5fcong_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fcong_5frhs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_cong_rhs x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fcong_5frhs.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fcong_5frhs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fcong_5frhs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fcong_5frhs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_cong_rhs.case_0 EoCases.__mk_cong_rhs.case_1

theorem eo__24mk_5fcong_5frhs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fcong_5frhs.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fcong_5frhs
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 952#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5fcong_5frhs s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_cong_rhs x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_952 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_952 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fcong_5frhs_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdistinct_5felim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdistinct_5felim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_distinct_elim.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_distinct_elim.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdistinct_5felim
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_distinct_elim.case_0
  store_step with CtorSpec.eo_distinct.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__mk_distinct_elim.case_0
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__mk_distinct_elim.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_distinct_elim.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v6 h_v8 h_v9 dropping h_v1 h_v2 h_v3 h_v5 hinv1 s1 v1 v2 v3 v5
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__mk_distinct_elim.case_0
  store_step with CtorSpec.eo_distinct.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v6 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  store_step with Store.apply_rep s3 v11 v6 _ _ hinv3 h64 h_v11 h_v6 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v6 h_v9 dropping h_v11 hinv3 s3 v11
  store_step with ih.eo__24mk_5fdistinct_5felim s4 v12 _ hinv4 h64 (hG.rem hrem) h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v6 h_v9 dropping h_v12 hinv4 s4 v12
  store_step with ih.eo__24mk_5fdistinct_5felim_5frec s5 v9 v6 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v9 h_v6 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v6 h_v9 hinv5 s5 v13 v6 v9
  case_done hinv6 hG with h_v14 in EoCases.__mk_distinct_elim.case_0 using hn_a0 hn_v1 hn_v2 hn_v5 hn_v6 hn_v8 hn_v9

theorem case_1_eo__24mk_5fdistinct_5felim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdistinct_5felim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_distinct_elim.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_distinct_elim.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdistinct_5felim
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_distinct_elim.case_1
  store_step with CtorSpec.eo_distinct.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__mk_distinct_elim.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__mk_distinct_elim.case_1 using hn_a0 hn_v1 hn_v2

/-- logos's `__mk_distinct_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdistinct_5felim.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __mk_distinct_elim x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_distinct_elim.case_0 x_a0, EoCases.__mk_distinct_elim.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __mk_distinct_elim
  unfold EoCases.__mk_distinct_elim.case_0 EoCases.__mk_distinct_elim.case_1
  logos_eq

theorem body_eo__24mk_5fdistinct_5felim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24mk_5fdistinct_5felim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_distinct_elim x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdistinct_5felim.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24mk_5fdistinct_5felim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24mk_5fdistinct_5felim_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24mk_5fdistinct_5felim_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__mk_distinct_elim.case_0 EoCases.__mk_distinct_elim.case_1

theorem eo__24mk_5fdistinct_5felim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdistinct_5felim.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24mk_5fdistinct_5felim
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 953#u32 _ [a0] rfl
    (fun s1 => body_eo__24mk_5fdistinct_5felim s1 a0) (fun s' t => Represents.rep s' t (__mk_distinct_elim x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_953 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_953 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdistinct_5felim_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdistinct_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdistinct_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_distinct_elim_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_distinct_elim_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdistinct_5felim_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_distinct_elim_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_distinct_elim_rec.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_distinct_elim_rec.case_0
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 a0 _ _ hinv4 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v7 h_v8 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_a2 h_v2 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v12 h_v7 hinv7 s7 v12 v7
  store_step with ih.eo__24mk_5fdistinct_5felim_5frec s8 a0 v2 a2 _ _ _ hinv8 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v13 dropping h_a0 h_a2 h_v2 hinv8 s8 v2
  store_step with Store.apply_mk_rep s9 v13 v14 _ _ hinv9 h64 h_v13 h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv9 s9 v13 v14
  case_done hinv10 hG with h_v15 in EoCases.__mk_distinct_elim_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24mk_5fdistinct_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdistinct_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_distinct_elim_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_distinct_elim_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdistinct_5felim_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_distinct_elim_rec.case_1
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a2 h_v1 dropping h_a1 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__mk_distinct_elim_rec.case_1
  case_done hinv1 hG with h_a2 in EoCases.__mk_distinct_elim_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

/-- logos's `__mk_distinct_elim_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdistinct_5felim_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_distinct_elim_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_distinct_elim_rec.case_0 x_a0 x_a1 x_a2, EoCases.__mk_distinct_elim_rec.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_distinct_elim_rec
  unfold EoCases.__mk_distinct_elim_rec.case_0 EoCases.__mk_distinct_elim_rec.case_1
  logos_eq

theorem body_eo__24mk_5fdistinct_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fdistinct_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_distinct_elim_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdistinct_5felim_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fdistinct_5felim_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fdistinct_5felim_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24mk_5fdistinct_5felim_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_distinct_elim_rec.case_0 EoCases.__mk_distinct_elim_rec.case_1

theorem eo__24mk_5fdistinct_5felim_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdistinct_5felim_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fdistinct_5felim_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 954#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5fdistinct_5felim_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_distinct_elim_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_954 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_954 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdistinct_5felim_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_collapse_updater_rhs.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_collapse_updater_rhs.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_collapse_updater_rhs.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_collapse_updater_rhs.case_0
  pat_destruct CtorSpec.eo_update.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__mk_dt_collapse_updater_rhs.case_0
  obtain hn_v7 := CtorSpec.eo_update.fields_ne_stuck hinv h_v4
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv1 s1
  store_step with ih.eo__24dt_5fget_5fselectors_5fof_5fapp s2 v9 v5 _ _ hinv2 h64 (hG.rem hrem) h_v9 h_v5 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv2 s2 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s3 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 h_v7 hinv3 h64 (hG.rem hrem) (by not_left_tac) as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 h_v8 he_v11 hinv3 e_v11 s3 v10 v8
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_is_neg s4 e_v12 (by rw [he_v12]; rfl) h_v11 hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 he_v12 hinv4 e_v12 s4 v11
  have h_ite_v26 := (show if_1_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs s5 v12 v5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_13 h_v5)
    · ite_branch hbv_13
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s5 hinv5 h64 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v12 v12
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 h_v13 dropping
      store_step with ih.eo__24dt_5fget_5fselectors_5fof_5fapp s7 v14 v5 _ _ hinv7 h64 (hG.rem hrem) h_v14 h_v5 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 h_v13 dropping h_v14 hinv7 s7 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_list_len n ih.eo__24eo_5fis_5flist_5fnil s8 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv8 h64 (hG.rem hrem) (by not_left_tac) as ⟨v16, s9, hinv9, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v13 h_v15 he_v16 hinv8 e_v16 s8 v13 v15
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s9 hinv9 h64 as ⟨v17, s10, hinv10, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v16 dropping hinv9 s9
      store_step with ih.eo__24eo_5ftypeof s10 v5 _ hinv10 h64 (hG.rem hrem) h_v5 as ⟨v18, s11, hinv11, h_v18⟩ growing hG carrying h_v2 h_v5 h_v7 h_v16 h_v17 dropping hinv10 s10
      store_step with ih.eo__24dt_5fget_5fselectors_5fof_5fapp s11 v18 v5 _ _ hinv11 h64 (hG.rem hrem) h_v18 h_v5 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying h_v2 h_v5 h_v7 h_v16 h_v17 dropping h_v18 hinv11 s11 v18
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s12 e_v20 (by rw [he_v20]; rfl) h_v17 h_v19 h_v7 hinv12 h64 (hG.rem hrem) (by not_left_tac) as ⟨v20, s13, hinv13, h_v20⟩ growing hG carrying h_v2 h_v5 h_v16 dropping h_v17 h_v19 h_v7 he_v20 hinv12 e_v20 s12 v17 v19 v7
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_neg s13 e_v21 (by rw [he_v21]; rfl) h_v20 hinv13 h64 as ⟨v21, s14, hinv14, h_v21⟩ growing hG carrying h_v2 h_v5 h_v16 dropping h_v20 he_v21 hinv13 e_v21 s13 v20
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_add s14 e_v22 (by rw [he_v22]; rfl) h_v16 h_v21 hinv14 h64 as ⟨v22, s15, hinv15, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v16 h_v21 he_v22 hinv14 e_v22 s14 v16 v21
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s15 1#u32 (-1) (by scalar_tac) hinv15 h64 as ⟨v23, s16, hinv16, h_v23⟩ growing hG carrying h_v2 h_v5 h_v22 dropping hinv15 s15
      step as ⟨e_v24, he_v24⟩
      store_step with Store.builtin_spec_add s16 e_v24 (by rw [he_v24]; rfl) h_v22 h_v23 hinv16 h64 as ⟨v24, s17, hinv17, h_v24⟩ growing hG carrying h_v2 h_v5 dropping h_v22 h_v23 he_v24 hinv16 e_v24 s16 v22 v23
      store_step with ih.eo__24dt_5fcollapse_5fupdater_5frhs s17 v5 v2 v24 _ _ _ hinv17 h64 (hG.rem hrem) h_v5 h_v2 h_v24 as ⟨v25, s18, hinv18, h_v25⟩ growing hG carrying dropping h_v2 h_v24 h_v5 hinv17 s17 v2 v24 v5
      ite_done hinv18 hG with (eo_ite_false_rep _ hx_13 h_v25)
    · ite_branch hbv_13
      ite_stuck hinv5 hG with hx_13)
  store_step with h_ite_v26 as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying dropping h_ite_v26 h_v12 h_v2 h_v5 h_v7 hinv5 s5 v12 v2 v5 v7
  case_done hinv6 hG with h_v26 in EoCases.__mk_dt_collapse_updater_rhs.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

theorem case_1_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_collapse_updater_rhs.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_collapse_updater_rhs.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_collapse_updater_rhs.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_collapse_updater_rhs.case_1
  pat_destruct CtorSpec.eo_tuple_2eupdate.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__mk_dt_collapse_updater_rhs.case_1
  obtain hn_v7 := CtorSpec.eo_tuple_2eupdate.fields_ne_stuck hinv h_v4
  store_step with ih.eo__24tuple_5fcollapse_5fupdater_5frhs s v5 v2 v7 _ _ _ hinv h64 hrem h_v5 h_v2 h_v7 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying dropping h_a0 h_v1 h_v2 h_v4 h_v5 h_v7 v1 v2 v4 v5 v7
  case_done hinv1 hG with h_v8 in EoCases.__mk_dt_collapse_updater_rhs.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

/-- logos's `__mk_dt_collapse_updater_rhs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5fcollapse_5fupdater_5frhs.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __mk_dt_collapse_updater_rhs x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_collapse_updater_rhs.case_0 x_a0, EoCases.__mk_dt_collapse_updater_rhs.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_collapse_updater_rhs
  unfold EoCases.__mk_dt_collapse_updater_rhs.case_0 EoCases.__mk_dt_collapse_updater_rhs.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_collapse_updater_rhs x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5fcollapse_5fupdater_5frhs.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__mk_dt_collapse_updater_rhs.case_0 EoCases.__mk_dt_collapse_updater_rhs.case_1

theorem eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5fcollapse_5fupdater_5frhs.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24mk_5fdt_5fcollapse_5fupdater_5frhs
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs s1 a0) (fun s' t => Represents.rep s' t (__mk_dt_collapse_updater_rhs x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5fcollapse_5fupdater_5frhs_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5fcons_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5fcons_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_cons_eq.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_cons_eq.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5fcons_5feq
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_cons_eq.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_cons_eq.case_0
  store_step with CtorSpec.eo_tuple.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_dt_cons_eq.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_dt_cons_eq.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_dt_cons_eq.case_0
  store_step with CtorSpec.eo_tuple.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mk_dt_cons_eq.case_0
  store_step with CtorSpec.eo_and.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v14 dropping hinv3 s3
  store_step with Store.apply_rep s4 v15 v5 _ _ hinv4 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping h_v15 h_v5 hinv4 s4 v15 v5
  store_step with Store.apply_rep s5 v16 v12 _ _ hinv5 h64 h_v16 h_v12 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v9 h_v14 dropping h_v12 h_v16 hinv5 s5 v12 v16
  store_step with Store.apply_rep s6 v14 v17 _ _ hinv6 h64 h_v14 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v9 dropping h_v14 h_v17 hinv6 s6 v14 v17
  store_step with ih.eo__24mk_5fdt_5fcons_5feq s7 v2 v9 _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v9 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v18 dropping h_v2 h_v9 hinv7 s7 v2 v9
  store_step with Store.apply_mk_rep s8 v18 v19 _ _ hinv8 h64 h_v18 h_v19 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v18 h_v19 hinv8 s8 v18 v19
  case_done hinv9 hG with h_v20 in EoCases.__mk_dt_cons_eq.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

theorem case_1_eo__24mk_5fdt_5fcons_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5fcons_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_cons_eq.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_cons_eq.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5fcons_5feq
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_cons_eq.case_1
  pat_unapply h_a1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_cons_eq.case_1
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v1 h_v2 h_v4 h_v5 dropping h_a0 h_a1
  store_step with ih.eo__24mk_5fdt_5fcons_5feq s1 v1 v4 _ _ hinv1 h64 (hG.rem hrem) h_v1 h_v4 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_v1 h_v4 hinv1 s1 v1 v4
  store_step with CtorSpec.eo_and.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v6 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v6 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v5 h_v6 h_v7 h_v8 dropping h_v2 h_v9 hinv4 s4 v2 v9
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v6 h_v7 h_v8 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v6 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v6 h_v7 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v12 v13 _ _ hinv8 h64 h_v12 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v6 h_v7 dropping h_v12 h_v13 hinv8 s8 v12 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s9 e_v15 (by rw [he_v15]; rfl) h_v6 h_v7 h_v14 hinv9 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying dropping h_v14 h_v6 h_v7 he_v15 hinv9 e_v15 s9 v14 v6 v7
  case_done hinv10 hG with h_v15 in EoCases.__mk_dt_cons_eq.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24mk_5fdt_5fcons_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24mk_5fdt_5fcons_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_cons_eq.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_cons_eq.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24mk_5fdt_5fcons_5feq
  have hG := Store.Grows.refl s
  pat_same a1 a0 with h_a1 h_a0 using hinv else hinv hG in EoCases.__mk_dt_cons_eq.case_2
  store_step with CtorSpec.eo_tuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping h_a1
  step as ⟨e_v1, he_v1⟩
  store_step with Store.builtin_spec_is_eq s1 e_v1 (by rw [he_v1]; rfl) h_a0 h_v0 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 he_v1 hinv1 e_v1 s1 v0
  have h_ite_v9 := (show if_2_eo__24mk_5fdt_5fcons_5feq s2 v1 a0 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24mk_5fdt_5fcons_5feq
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
      have h_ite_v8 := (show if_1_eo__24mk_5fdt_5fcons_5feq s4 v4 a0 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24mk_5fdt_5fcons_5feq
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
      store_step with h_ite_v8 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_a0 h_ite_v8 h_v4 v4
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_2 h_v8)
    · ite_branch hbv_2
      ite_stuck hinv2 hG with hx_2)
  store_step with h_ite_v9 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying dropping h_a0 h_ite_v9 h_v1 hinv2 s2 v1
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v9 dropping hinv3 s3
  have h_req_v12 := (show requires_3_eo__24mk_5fdt_5fcons_5feq s4 v9 v10 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_3_eo__24mk_5fdt_5fcons_5feq
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v9 v10 with h_v9 h_v10 using hinv4 hG
    req_stuck h_v9 as hq_v9 using hinv4 hG
    store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying dropping h_v10 h_v9 hinv4 s4 v10 v9
    req_done hinv5 hG with h_v11 using hq_v9)
  store_step with h_req_v12 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying dropping h_req_v12 h_v10 h_v9 hinv4 s4 v10 v9
  case_done hinv6 hG with h_v12 in EoCases.__mk_dt_cons_eq.case_2 using hn_a0 hn_a1

/-- logos's `__mk_dt_cons_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5fcons_5feq.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_dt_cons_eq x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_cons_eq.case_0 x_a0 x_a1, EoCases.__mk_dt_cons_eq.case_1 x_a0 x_a1, EoCases.__mk_dt_cons_eq.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_cons_eq
  unfold EoCases.__mk_dt_cons_eq.case_0 EoCases.__mk_dt_cons_eq.case_1 EoCases.__mk_dt_cons_eq.case_2
  logos_eq

theorem body_eo__24mk_5fdt_5fcons_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fdt_5fcons_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_cons_eq x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5fcons_5feq.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fdt_5fcons_5feq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5fcons_5feq_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fdt_5fcons_5feq_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with case_2_eo__24mk_5fdt_5fcons_5feq_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__mk_dt_cons_eq.case_0 EoCases.__mk_dt_cons_eq.case_1 EoCases.__mk_dt_cons_eq.case_2

theorem eo__24mk_5fdt_5fcons_5feq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5fcons_5feq.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fdt_5fcons_5feq
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 956#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5fdt_5fcons_5feq s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_dt_cons_eq x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_956 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_956 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5fcons_5feq_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5finst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5finst s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5finst
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_inst.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_inst.case_0
  store_step with CtorSpec.eo_Tuple.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst.case_0
  store_step with CtorSpec.eo_tuple.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same a1 v7 with h_a1 h_v7 using hinv2 else hinv2 hG in EoCases.__mk_dt_inst.case_0
  store_step with CtorSpec.eo_Tuple.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a2 h_v2 h_v5 dropping h_a1 h_v7 hinv2 s2 v7
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a2 h_v2 dropping h_v5 h_v8 hinv3 s3 v5 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a2 dropping h_v2 h_v9 hinv4 s4 v2 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by scalar_tac) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a2 h_v10 dropping hinv5 s5
  store_step with ih.eo__24mk_5fdt_5finst_5ftuple_5frec s6 v10 a2 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v10 h_a2 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_a2 h_v10 h_v11 hinv6 s6 v10 v11
  case_done hinv7 hG with h_v12 in EoCases.__mk_dt_inst.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24mk_5fdt_5finst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5finst s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5finst
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_UnitTuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst.case_1
  store_step with CtorSpec.eo_tuple_2eunit.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__mk_dt_inst.case_1
  store_step with CtorSpec.eo_tuple_2eunit.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__mk_dt_inst.case_1 using hn_a0 hn_a1 hn_a2

theorem case_2_eo__24mk_5fdt_5finst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24mk_5fdt_5finst s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24mk_5fdt_5finst
  have hG := Store.Grows.refl s
  store_step with ih.eo__24dt_5fget_5fselectors s a0 a1 _ _ hinv h64 hrem h_a0 h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with ih.eo__24eo_5fdt_5fconstructors s2 a0 _ hinv2 h64 (hG.rem hrem) h_a0 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with ih.eo__24dt_5fget_5fconstructors s4 a0 _ hinv4 h64 (hG.rem hrem) h_a0 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_a2 h_v0 h_v1 h_v2 h_v3 dropping h_a0 hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s5 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 h_a1 hinv5 h64 (hG.rem hrem) (by not_left_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a2 h_v0 h_v1 h_v2 dropping h_a1 h_v3 h_v4 he_v5 hinv5 e_v5 s5 v3 v4
  store_step with ih.eo__24assoc_5fnil_5fnth s6 v1 v2 v5 _ _ _ hinv6 h64 (hG.rem hrem) h_v1 h_v2 h_v5 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a2 h_v0 dropping h_v1 h_v2 h_v5 hinv6 s6 v1 v2 v5
  store_step with ih.eo__24mk_5fdt_5finst_5frec s7 v0 a2 v6 _ _ _ hinv7 h64 (hG.rem hrem) h_v0 h_a2 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_a2 h_v0 h_v6 hinv7 s7 v0 v6
  case_done hinv8 hG with h_v7 in EoCases.__mk_dt_inst.case_2 using hn_a0 hn_a1 hn_a2

/-- logos's `__mk_dt_inst` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5finst.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_dt_inst x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_inst.case_0 x_a0 x_a1 x_a2, EoCases.__mk_dt_inst.case_1 x_a0 x_a1 x_a2, EoCases.__mk_dt_inst.case_2 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_inst
  unfold EoCases.__mk_dt_inst.case_0 EoCases.__mk_dt_inst.case_1 EoCases.__mk_dt_inst.case_2
  logos_eq

theorem body_eo__24mk_5fdt_5finst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fdt_5finst s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_inst x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5finst.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fdt_5finst
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5finst_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24mk_5fdt_5finst_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24mk_5fdt_5finst_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 in EoCases.__mk_dt_inst.case_0 EoCases.__mk_dt_inst.case_1 EoCases.__mk_dt_inst.case_2

theorem eo__24mk_5fdt_5finst_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5finst.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fdt_5finst
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fdt_5finst s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_dt_inst x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5finst_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5finst_5fprem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5finst_5fprem s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst_prem.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_prem.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5finst_5fprem
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_prem.case_0
  store_step with ih.eo__24eo_5ftypeof s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  store_step with ih.eo__24mk_5fdt_5finst_5ftuple s2 v1 a1 _ _ hinv2 h64 (hG.rem hrem) h_v1 h_a1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__mk_dt_inst_prem.case_0 using hn_a0 hn_a1

theorem case_1_eo__24mk_5fdt_5finst_5fprem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5finst_5fprem s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst_prem.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_prem.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5finst_5fprem
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_prem.case_1
  pat_destruct CtorSpec.eo_is.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__mk_dt_inst_prem.case_1
  obtain hn_v4 := CtorSpec.eo_is.fields_ne_stuck hinv h_v1
  pat_same a1 v2 with h_a1 h_v2 using hinv else hinv hG in EoCases.__mk_dt_inst_prem.case_1
  store_step with ih.eo__24eo_5ftypeof s v2 _ hinv h64 hrem h_v2 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_a1 h_v1 v1
  store_step with ih.eo__24mk_5fdt_5finst s1 v5 v4 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_v5 h_v4 h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_v2 h_v4 h_v5 hinv1 s1 v2 v4 v5
  case_done hinv2 hG with h_v6 in EoCases.__mk_dt_inst_prem.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4

/-- logos's `__mk_dt_inst_prem` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5finst_5fprem.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_dt_inst_prem x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_inst_prem.case_0 x_a0 x_a1, EoCases.__mk_dt_inst_prem.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_inst_prem
  unfold EoCases.__mk_dt_inst_prem.case_0 EoCases.__mk_dt_inst_prem.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5finst_5fprem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fdt_5finst_5fprem s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_inst_prem x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5finst_5fprem.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fdt_5finst_5fprem
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5finst_5fprem_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fdt_5finst_5fprem_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_dt_inst_prem.case_0 EoCases.__mk_dt_inst_prem.case_1

theorem eo__24mk_5fdt_5finst_5fprem_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5finst_5fprem.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fdt_5finst_5fprem
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fdt_5finst_5fprem s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_dt_inst_prem x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5finst_5fprem_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5finst_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5finst_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_dt_inst_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__mk_dt_inst_rec.case_0 x_a0 x_a1 x_a2 = some (__mk_dt_inst_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5finst_5frec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a2 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_rec.case_0
  case_done hinv1 hG with h_a2 in EoCases.__mk_dt_inst_rec.case_0 using hn_a0 hn_a1 hn_a2

theorem case_1_eo__24mk_5fdt_5finst_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5finst_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_dt_inst_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__mk_dt_inst_rec.case_1 x_a0 x_a1 x_a2 = some (__mk_dt_inst_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5finst_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_rec.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_rec.case_1
  store_step with Store.apply_rep s1 v5 a1 _ _ hinv1 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with Store.apply_rep s2 a2 v7 _ _ hinv2 h64 h_a2 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 dropping h_a2 h_v7 hinv2 s2 v7
  case_again hinv3 hG with h_v2 h_a1 h_v8 in EoCases.__mk_dt_inst_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__mk_dt_inst_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5finst_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_dt_inst_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_inst_rec.case_0 x_a0 x_a1 x_a2, EoCases.__mk_dt_inst_rec.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_inst_rec
  unfold EoCases.__mk_dt_inst_rec.case_0 EoCases.__mk_dt_inst_rec.case_1
  logos_eq

theorem step_eo__24mk_5fdt_5finst_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24mk_5fdt_5finst_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__mk_dt_inst_rec x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __mk_dt_inst_rec x_a0 x_a1 x_a2 = __mk_dt_inst_rec y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5finst_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24mk_5fdt_5finst_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with case_0_eo__24mk_5fdt_5finst_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with case_1_eo__24mk_5fdt_5finst_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_dt_inst_rec.case_0 EoCases.__mk_dt_inst_rec.case_1

theorem body_eo__24mk_5fdt_5finst_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fdt_5finst_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_inst_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24mk_5fdt_5finst_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_inst_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24mk_5fdt_5finst_5frec body_eo__24mk_5fdt_5finst_5frec_loop
  step with step_eo__24mk_5fdt_5finst_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, hnext, hrep0, hrep1, hrep2, heq⟩ := hr
      simp only
      have hlen : next.length = 3 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 s1 y0 y1 y2 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2
      unfold body_eo__24mk_5fdt_5finst_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24mk_5fdt_5finst_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5finst_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fdt_5finst_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 959#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5fdt_5finst_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_dt_inst_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_959 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_959 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5finst_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5finst_5ftuple_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5finst_5ftuple s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst_tuple.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_tuple.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5finst_5ftuple
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_tuple.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_tuple.case_0
  store_step with CtorSpec.eo_Tuple.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_tuple.case_0
  store_step with CtorSpec.eo_Tuple.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 dropping h_v2 h_v8 hinv3 s3 v2 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v9 dropping hinv4 s4
  store_step with ih.eo__24mk_5fdt_5finst_5ftuple_5frec s5 v9 a1 v10 _ _ _ hinv5 h64 (hG.rem hrem) h_v9 h_a1 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_a1 h_v10 h_v9 hinv5 s5 v10 v9
  case_done hinv6 hG with h_v11 in EoCases.__mk_dt_inst_tuple.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24mk_5fdt_5finst_5ftuple_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5finst_5ftuple s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst_tuple.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_tuple.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5finst_5ftuple
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_UnitTuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_tuple.case_1
  store_step with CtorSpec.eo_tuple_2eunit.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__mk_dt_inst_tuple.case_1 using hn_a0 hn_a1

/-- logos's `__mk_dt_inst_tuple` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5finst_5ftuple.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_dt_inst_tuple x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_inst_tuple.case_0 x_a0 x_a1, EoCases.__mk_dt_inst_tuple.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_inst_tuple
  unfold EoCases.__mk_dt_inst_tuple.case_0 EoCases.__mk_dt_inst_tuple.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5finst_5ftuple_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fdt_5finst_5ftuple s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_inst_tuple x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5finst_5ftuple.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fdt_5finst_5ftuple
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5finst_5ftuple_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fdt_5finst_5ftuple_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_dt_inst_tuple.case_0 EoCases.__mk_dt_inst_tuple.case_1

theorem eo__24mk_5fdt_5finst_5ftuple_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5finst_5ftuple.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fdt_5finst_5ftuple
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fdt_5finst_5ftuple s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_dt_inst_tuple x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5finst_5ftuple_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5finst_5ftuple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5finst_5ftuple_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst_tuple_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_tuple_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5finst_5ftuple_5frec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_UnitTuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_tuple_rec.case_0
  store_step with CtorSpec.eo_tuple_2eunit.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__mk_dt_inst_tuple_rec.case_0 using hn_a0 hn_a1 hn_a2

theorem case_1_eo__24mk_5fdt_5finst_5ftuple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5finst_5ftuple_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_inst_tuple_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_inst_tuple_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5finst_5ftuple_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_tuple_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_inst_tuple_rec.case_1
  store_step with CtorSpec.eo_Tuple.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_dt_inst_tuple_rec.case_1
  store_step with CtorSpec.eo_tuple.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_tuple_2eselect.construct s2 e_v8 (by rw [he_v8]; rfl) h_a2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with Store.apply_rep s3 v8 a1 _ _ hinv3 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v7 v9 _ _ hinv4 h64 h_v7 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v7 h_v9 hinv4 s4 v7 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by scalar_tac) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_a2 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_v2 h_v10 dropping h_a2 h_v11 he_v12 hinv6 e_v12 s6 v11
  store_step with ih.eo__24mk_5fdt_5finst_5ftuple_5frec s7 v2 a1 v12 _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_a1 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v10 dropping h_a1 h_v12 h_v2 hinv7 s7 v12 v2
  store_step with Store.apply_mk_rep s8 v10 v13 _ _ hinv8 h64 h_v10 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v10 h_v13 hinv8 s8 v10 v13
  case_done hinv9 hG with h_v14 in EoCases.__mk_dt_inst_tuple_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__mk_dt_inst_tuple_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5finst_5ftuple_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_dt_inst_tuple_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_inst_tuple_rec.case_0 x_a0 x_a1 x_a2, EoCases.__mk_dt_inst_tuple_rec.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_inst_tuple_rec
  unfold EoCases.__mk_dt_inst_tuple_rec.case_0 EoCases.__mk_dt_inst_tuple_rec.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5finst_5ftuple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fdt_5finst_5ftuple_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_inst_tuple_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5finst_5ftuple_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fdt_5finst_5ftuple_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5finst_5ftuple_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24mk_5fdt_5finst_5ftuple_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_dt_inst_tuple_rec.case_0 EoCases.__mk_dt_inst_tuple_rec.case_1

theorem eo__24mk_5fdt_5finst_5ftuple_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5finst_5ftuple_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fdt_5finst_5ftuple_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 961#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5fdt_5finst_5ftuple_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_dt_inst_tuple_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_961 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_961 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5finst_5ftuple_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5fsplit s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_split.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_split.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5fsplit
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_dt_split.case_0
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__mk_dt_split.case_0 using hn_a0 hn_a1

theorem case_1_eo__24mk_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5fsplit s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_split.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_split.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5fsplit
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_split.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_split.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_dt_split.case_1
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_is.construct s2 e_v8 (by rw [he_v8]; rfl) h_v5 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v5 he_v8 hinv2 e_v8 s2 v5
  store_step with Store.apply_rep s3 v8 a1 _ _ hinv3 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v7 v9 _ _ hinv4 h64 h_v7 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 dropping h_v7 h_v9 hinv4 s4 v7 v9
  store_step with ih.eo__24mk_5fdt_5fsplit s5 v2 a1 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v10 dropping h_a1 h_v2 hinv5 s5 v2
  store_step with Store.apply_mk_rep s6 v10 v11 _ _ hinv6 h64 h_v10 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v10 h_v11 hinv6 s6 v10 v11
  case_done hinv7 hG with h_v12 in EoCases.__mk_dt_split.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__mk_dt_split` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5fsplit.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_dt_split x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_split.case_0 x_a0 x_a1, EoCases.__mk_dt_split.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_split
  unfold EoCases.__mk_dt_split.case_0 EoCases.__mk_dt_split.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fdt_5fsplit s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_split x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5fsplit.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fdt_5fsplit
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5fsplit_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fdt_5fsplit_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_dt_split.case_0 EoCases.__mk_dt_split.case_1

theorem eo__24mk_5fdt_5fsplit_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5fsplit.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fdt_5fsplit
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 962#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5fdt_5fsplit s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_dt_split x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_962 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_962 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5fsplit_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5fupdater_5felim_5fconc_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5fupdater_5felim_5fconc s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_updater_elim_conc.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_updater_elim_conc.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5fupdater_5felim_5fconc
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_0
  pat_destruct CtorSpec.eo_tuple_2eupdate.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_0
  obtain hn_v7 := CtorSpec.eo_tuple_2eupdate.fields_ne_stuck hinv h_v4
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_tuple_2eupdate.construct s e_v8 (by rw [he_v8]; rfl) h_v7 hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_a0 h_v1 h_v4 h_v7 he_v8 e_v8 v1 v4 v7
  store_step with Store.apply_rep s1 v8 v5 _ _ hinv1 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v8 hinv1 s1 v8
  store_step with Store.apply_rep s2 v9 v2 _ _ hinv2 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a1 h_v5 dropping h_v2 h_v9 hinv2 s2 v2 v9
  store_step with CtorSpec.eo_tuple.constant s3 hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a1 h_v5 h_v10 dropping hinv3 s3
  store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_a1 h_v10 h_v11 dropping h_v5 hinv4 s4 v5
  store_step with CtorSpec.eo_tuple.constant s5 hinv5 h64 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_a1 h_v10 h_v11 h_v12 dropping hinv5 s5
  store_step with ih.eo__24dt_5fget_5fselectors s6 v12 v13 _ _ hinv6 h64 (hG.rem hrem) h_v12 h_v13 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_a1 h_v10 h_v11 dropping h_v12 h_v13 hinv6 s6 v12 v13
  store_step with ih.eo__24mk_5fdt_5fupdater_5felim_5frhs s7 v10 v11 v14 _ _ _ hinv7 h64 (hG.rem hrem) h_v10 h_v11 h_v14 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying h_a1 dropping h_v10 h_v11 h_v14 hinv7 s7 v10 v11 v14
  have h_req_v17 := (show requires_0_eo__24mk_5fdt_5fupdater_5felim_5fconc s8 v15 a1 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24mk_5fdt_5fupdater_5felim_5fconc
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s8
    req_same v15 a1 with h_v15 h_a1 using hinv8 hG
    req_stuck h_v15 as hq_v15 using hinv8 hG
    store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v16, s9, hinv9, h_v16⟩ growing hG carrying dropping h_a1 h_v15 hinv8 s8 v15
    req_done hinv9 hG with h_v16 using hq_v15)
  store_step with h_req_v17 as ⟨v17, s10, hinv10, h_v17⟩ growing hG carrying dropping h_req_v17 h_v15 hinv8 s8 v15
  case_done hinv10 hG with h_v17 in EoCases.__mk_dt_updater_elim_conc.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

theorem case_1_eo__24mk_5fdt_5fupdater_5felim_5fconc_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5fupdater_5felim_5fconc s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_updater_elim_conc.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_updater_elim_conc.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5fupdater_5felim_5fconc
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_destruct CtorSpec.eo_update.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_1
  obtain hn_v7 := CtorSpec.eo_update.fields_ne_stuck hinv h_v4
  pat_unapply h_a1 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_conc.case_1
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v17, s1, hinv1, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v10 h_v13 h_v15 h_v16 dropping h_a0 h_a1 h_v1 h_v12 h_v4 h_v9 v1 v12 v4 v9
  pat_same v15 v17 with h_v15 h_v17 using hinv1 else hinv1 hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv1 else hinv1 hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_destruct CtorSpec.eo_is.destruct h_v19 as ⟨v22, x_v22, h_v22⟩ else hinv1 hG in EoCases.__mk_dt_updater_elim_conc.case_1
  obtain hn_v22 := CtorSpec.eo_is.fields_ne_stuck hinv1 h_v19
  pat_same v20 v5 with h_v20 h_v5 using hinv1 else hinv1 hG in EoCases.__mk_dt_updater_elim_conc.case_1
  pat_same v10 v5 with h_v10 h_v5 using hinv1 else hinv1 hG in EoCases.__mk_dt_updater_elim_conc.case_1
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo_update.construct s1 e_v23 (by rw [he_v23]; rfl) h_v7 hinv1 h64 as ⟨v23, s2, hinv2, h_v23⟩ growing hG carrying h_v2 h_v5 h_v13 h_v22 dropping h_v10 h_v15 h_v16 h_v17 h_v19 h_v20 h_v7 he_v23 hinv1 e_v23 s1 v10 v15 v16 v17 v19 v20 v7
  store_step with Store.apply_rep s2 v23 v5 _ _ hinv2 h64 h_v23 h_v5 (by ns_tac) (by ns_tac) as ⟨v24, s3, hinv3, h_v24⟩ growing hG carrying h_v2 h_v5 h_v13 h_v22 dropping h_v23 hinv2 s2 v23
  store_step with Store.apply_rep s3 v24 v2 _ _ hinv3 h64 h_v24 h_v2 (by ns_tac) (by ns_tac) as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_v5 h_v13 h_v22 dropping h_v2 h_v24 hinv3 s3 v2 v24
  store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_v13 h_v22 h_v25 dropping h_v5 hinv4 s4 v5
  store_step with ih.eo__24dt_5fget_5fselectors s5 v26 v22 _ _ hinv5 h64 (hG.rem hrem) h_v26 h_v22 as ⟨v27, s6, hinv6, h_v27⟩ growing hG carrying h_v13 h_v22 h_v25 dropping h_v26 hinv5 s5 v26
  store_step with ih.eo__24mk_5fdt_5fupdater_5felim_5frhs s6 v25 v22 v27 _ _ _ hinv6 h64 (hG.rem hrem) h_v25 h_v22 h_v27 as ⟨v28, s7, hinv7, h_v28⟩ growing hG carrying h_v13 dropping h_v22 h_v25 h_v27 hinv6 s6 v22 v25 v27
  have h_req_v30 := (show requires_1_eo__24mk_5fdt_5fupdater_5felim_5fconc s7 v28 v13 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24mk_5fdt_5fupdater_5felim_5fconc
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    req_same v28 v13 with h_v28 h_v13 using hinv7 hG
    req_stuck h_v28 as hq_v28 using hinv7 hG
    store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v29, s8, hinv8, h_v29⟩ growing hG carrying dropping h_v13 h_v28 hinv7 s7 v13 v28
    req_done hinv8 hG with h_v29 using hq_v28)
  store_step with h_req_v30 as ⟨v30, s9, hinv9, h_v30⟩ growing hG carrying dropping h_req_v30 h_v13 h_v28 hinv7 s7 v13 v28
  case_done hinv9 hG with h_v30 in EoCases.__mk_dt_updater_elim_conc.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v9 hn_v10 hn_v12 hn_v13 hn_v15 hn_v16 hn_v19 hn_v20 hn_v22

/-- logos's `__mk_dt_updater_elim_conc` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5fupdater_5felim_5fconc.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_dt_updater_elim_conc x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_updater_elim_conc.case_0 x_a0 x_a1, EoCases.__mk_dt_updater_elim_conc.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_updater_elim_conc
  unfold EoCases.__mk_dt_updater_elim_conc.case_0 EoCases.__mk_dt_updater_elim_conc.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5fupdater_5felim_5fconc_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fdt_5fupdater_5felim_5fconc s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_updater_elim_conc x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5fupdater_5felim_5fconc.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fdt_5fupdater_5felim_5fconc
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5fupdater_5felim_5fconc_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fdt_5fupdater_5felim_5fconc_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_dt_updater_elim_conc.case_0 EoCases.__mk_dt_updater_elim_conc.case_1

theorem eo__24mk_5fdt_5fupdater_5felim_5fconc_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5fupdater_5felim_5fconc.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fdt_5fupdater_5felim_5fconc
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fdt_5fupdater_5felim_5fconc s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_dt_updater_elim_conc x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5fupdater_5felim_5fconc_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fdt_5fupdater_5felim_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fdt_5fupdater_5felim_5frhs s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_updater_elim_rhs.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_updater_elim_rhs.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fdt_5fupdater_5felim_5frhs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_rhs.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_rhs.case_0
  pat_destruct CtorSpec.eo_update.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__mk_dt_updater_elim_rhs.case_0
  obtain hn_v7 := CtorSpec.eo_update.fields_ne_stuck hinv h_v4
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 dropping h_a0 h_v1 h_v4 v1 v4
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s1 e_v9 (by rw [he_v9]; rfl) h_v8 h_a2 h_v7 hinv1 h64 (hG.rem hrem) (by not_left_tac) as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 dropping h_v8 he_v9 hinv1 e_v9 s1 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_neg s2 e_v10 (by rw [he_v10]; rfl) h_v9 hinv2 h64 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 dropping h_v9 he_v10 hinv2 e_v10 s2 v9
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 h_v10 dropping hinv3 s3
  have h_req_v24 := (show requires_0_eo__24mk_5fdt_5fupdater_5felim_5frhs s4 v10 v11 v7 v5 v2 a1 a2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24mk_5fdt_5fupdater_5felim_5frhs
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v10 v11 with h_v10 h_v11 using hinv4 hG
    req_stuck h_v10 as hq_v10 using hinv4 hG
    step as ⟨e_v12, he_v12⟩
    store_step with CtorSpec.eo_update.construct s4 e_v12 (by rw [he_v12]; rfl) h_v7 hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v10 h_v11 h_v7 he_v12 hinv4 e_v12 s4 v10 v11 v7
    store_step with Store.apply_rep s5 v12 v5 _ _ hinv5 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v12 hinv5 s5 v12
    store_step with Store.apply_rep s6 v13 v2 _ _ hinv6 h64 h_v13 h_v2 (by ns_tac) (by ns_tac) as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_a1 h_a2 h_v5 dropping h_v13 h_v2 hinv6 s6 v13 v2
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s7 hinv7 h64 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying h_a1 h_a2 h_v5 h_v14 dropping hinv7 s7
    store_step with ih.eo__24eo_5ftypeof s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v16, s9, hinv9, h_v16⟩ growing hG carrying h_a1 h_a2 h_v5 h_v14 h_v15 dropping hinv8 s8
    store_step with ih.eo__24eo_5fdt_5fconstructors s9 v16 _ hinv9 h64 (hG.rem hrem) h_v16 as ⟨v17, s10, hinv10, h_v17⟩ growing hG carrying h_a1 h_a2 h_v5 h_v14 h_v15 dropping h_v16 hinv9 s9 v16
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s10 hinv10 h64 as ⟨v18, s11, hinv11, h_v18⟩ growing hG carrying h_a1 h_a2 h_v5 h_v14 h_v15 h_v17 dropping hinv10 s10
    store_step with ih.eo__24eo_5ftypeof s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying h_a1 h_a2 h_v14 h_v15 h_v17 h_v18 dropping h_v5 hinv11 s11 v5
    store_step with ih.eo__24dt_5fget_5fconstructors s12 v19 _ hinv12 h64 (hG.rem hrem) h_v19 as ⟨v20, s13, hinv13, h_v20⟩ growing hG carrying h_a1 h_a2 h_v14 h_v15 h_v17 h_v18 dropping h_v19 hinv12 s12 v19
    step as ⟨e_v21, he_v21⟩
    store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s13 e_v21 (by rw [he_v21]; rfl) h_v18 h_v20 h_a1 hinv13 h64 (hG.rem hrem) (by not_left_tac) as ⟨v21, s14, hinv14, h_v21⟩ growing hG carrying h_a2 h_v14 h_v15 h_v17 dropping h_a1 h_v18 h_v20 he_v21 hinv13 e_v21 s13 v18 v20
    store_step with ih.eo__24assoc_5fnil_5fnth s14 v15 v17 v21 _ _ _ hinv14 h64 (hG.rem hrem) h_v15 h_v17 h_v21 as ⟨v22, s15, hinv15, h_v22⟩ growing hG carrying h_a2 h_v14 dropping h_v15 h_v17 h_v21 hinv14 s14 v15 v17 v21
    store_step with ih.eo__24dt_5fupdater_5felim_5frhs s15 v14 a2 v22 _ _ _ hinv15 h64 (hG.rem hrem) h_v14 h_a2 h_v22 as ⟨v23, s16, hinv16, h_v23⟩ growing hG carrying dropping h_a2 h_v14 h_v22 hinv15 s15 v14 v22
    req_done hinv16 hG with h_v23 using hq_v10)
  store_step with h_req_v24 as ⟨v24, s17, hinv17, h_v24⟩ growing hG carrying dropping h_a2 h_req_v24 h_v10 h_v11 h_v2 h_v5 h_v7 hinv4 s4 v10 v11 v2 v5 v7
  case_done hinv17 hG with h_v24 in EoCases.__mk_dt_updater_elim_rhs.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

theorem case_1_eo__24mk_5fdt_5fupdater_5felim_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fdt_5fupdater_5felim_5frhs s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_dt_updater_elim_rhs.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_dt_updater_elim_rhs.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fdt_5fupdater_5felim_5frhs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_rhs.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_dt_updater_elim_rhs.case_1
  pat_destruct CtorSpec.eo_tuple_2eupdate.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__mk_dt_updater_elim_rhs.case_1
  obtain hn_v7 := CtorSpec.eo_tuple_2eupdate.fields_ne_stuck hinv h_v4
  store_step with CtorSpec.eo_tuple.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same a1 v8 with h_a1 h_v8 using hinv1 else hinv1 hG in EoCases.__mk_dt_updater_elim_rhs.case_1
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_tuple_2eupdate.construct s1 e_v9 (by rw [he_v9]; rfl) h_v7 hinv1 h64 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_a2 h_v2 h_v5 dropping h_a1 h_v7 h_v8 he_v9 hinv1 e_v9 s1 v7 v8
  store_step with Store.apply_rep s2 v9 v5 _ _ hinv2 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a2 h_v2 dropping h_v5 h_v9 hinv2 s2 v5 v9
  store_step with Store.apply_rep s3 v10 v2 _ _ hinv3 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a2 dropping h_v10 h_v2 hinv3 s3 v10 v2
  store_step with ih.eo__24tuple_5fupdater_5felim_5frhs s4 v11 a2 _ _ hinv4 h64 (hG.rem hrem) h_v11 h_a2 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying dropping h_a2 h_v11 hinv4 s4 v11
  case_done hinv5 hG with h_v12 in EoCases.__mk_dt_updater_elim_rhs.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

/-- logos's `__mk_dt_updater_elim_rhs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fdt_5fupdater_5felim_5frhs.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_dt_updater_elim_rhs x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_dt_updater_elim_rhs.case_0 x_a0 x_a1 x_a2, EoCases.__mk_dt_updater_elim_rhs.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_dt_updater_elim_rhs
  unfold EoCases.__mk_dt_updater_elim_rhs.case_0 EoCases.__mk_dt_updater_elim_rhs.case_1
  logos_eq

theorem body_eo__24mk_5fdt_5fupdater_5felim_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fdt_5fupdater_5felim_5frhs s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_dt_updater_elim_rhs x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fdt_5fupdater_5felim_5frhs.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fdt_5fupdater_5felim_5frhs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fdt_5fupdater_5felim_5frhs_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24mk_5fdt_5fupdater_5felim_5frhs_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_dt_updater_elim_rhs.case_0 EoCases.__mk_dt_updater_elim_rhs.case_1

theorem eo__24mk_5fdt_5fupdater_5felim_5frhs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fdt_5fupdater_5felim_5frhs.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fdt_5fupdater_5felim_5frhs
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fdt_5fupdater_5felim_5frhs s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_dt_updater_elim_rhs x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fdt_5fupdater_5felim_5frhs_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fho_5fcong_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fho_5fcong s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_ho_cong.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__mk_ho_cong.case_0 x_a0 x_a1 x_a2 = some (__mk_ho_cong y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__mk_ho_cong.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fho_5fcong
  have hG := Store.Grows.refl s
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_ho_cong.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_ho_cong.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 h_v4 h_v5 dropping h_a2 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_ho_cong.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_ho_cong.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_ho_cong.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a1 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mk_ho_cong.case_0
  store_step with Store.apply_rep s2 a0 v12 _ _ hinv2 h64 h_a0 h_v12 (by ns_tac) (by ns_tac) as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a1 h_v2 h_v9 dropping h_a0 h_v11 h_v12 h_v13 hinv2 s2 v11 v12 v13
  store_step with Store.apply_rep s3 a1 v9 _ _ hinv3 h64 h_a1 h_v9 (by ns_tac) (by ns_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v14 dropping h_a1 h_v9 hinv3 s3 v9
  case_again hinv4 hG with h_v14 h_v15 h_v2 in EoCases.__mk_ho_cong.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

theorem case_1_eo__24mk_5fho_5fcong_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fho_5fcong s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_ho_cong.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__mk_ho_cong.case_1 x_a0 x_a1 x_a2 = some (__mk_ho_cong y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__mk_ho_cong.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fho_5fcong
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  pat_same a2 v0 with h_a2 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_ho_cong.case_1
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 dropping h_a2 h_v0 hinv1 s1 v0
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 dropping h_a0 h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_a1 h_v2 hinv3 s3 v2
  case_done hinv4 hG with h_v3 in EoCases.__mk_ho_cong.case_1 using hn_a0 hn_a1 hn_a2

/-- logos's `__mk_ho_cong` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fho_5fcong.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_ho_cong x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_ho_cong.case_0 x_a0 x_a1 x_a2, EoCases.__mk_ho_cong.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_ho_cong
  unfold EoCases.__mk_ho_cong.case_0 EoCases.__mk_ho_cong.case_1
  logos_eq

theorem step_eo__24mk_5fho_5fcong_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24mk_5fho_5fcong s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__mk_ho_cong x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __mk_ho_cong x_a0 x_a1 x_a2 = __mk_ho_cong y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fho_5fcong.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24mk_5fho_5fcong
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with case_0_eo__24mk_5fho_5fcong_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with case_1_eo__24mk_5fho_5fcong_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_ho_cong.case_0 EoCases.__mk_ho_cong.case_1

theorem body_eo__24mk_5fho_5fcong_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fho_5fcong s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_ho_cong x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24mk_5fho_5fcong s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_ho_cong x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24mk_5fho_5fcong body_eo__24mk_5fho_5fcong_loop
  step with step_eo__24mk_5fho_5fcong_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, hnext, hrep0, hrep1, hrep2, heq⟩ := hr
      simp only
      have hlen : next.length = 3 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 s1 y0 y1 y2 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2
      unfold body_eo__24mk_5fho_5fcong at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24mk_5fho_5fcong_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fho_5fcong.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fho_5fcong
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 965#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5fho_5fcong s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_ho_cong x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_965 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_965 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fho_5fcong_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fnary_5fcong_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fnary_5fcong_5frhs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_nary_cong_rhs.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_nary_cong_rhs.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fnary_5fcong_5frhs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_nary_cong_rhs.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_nary_cong_rhs.case_0
  pat_unapply h_a1 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__mk_nary_cong_rhs.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__mk_nary_cong_rhs.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_v2 h_v4 h_v5 h_v8 h_v10 h_v11 dropping h_a0 h_a1 h_v1 h_v7 v1 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv1 else hinv1 hG in EoCases.__mk_nary_cong_rhs.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__mk_nary_cong_rhs.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv1 else hinv1 hG in EoCases.__mk_nary_cong_rhs.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_v2 h_v4 h_v5 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv1 s1 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv2 else hinv2 hG in EoCases.__mk_nary_cong_rhs.case_0
  pat_same v18 v5 with h_v18 h_v5 using hinv2 else hinv2 hG in EoCases.__mk_nary_cong_rhs.case_0
  store_step with Store.apply_rep s2 v4 v15 _ _ hinv2 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v8 dropping h_v15 h_v17 h_v18 h_v19 h_v4 h_v5 hinv2 s2 v15 v17 v18 v19 v4 v5
  store_step with ih.eo__24mk_5fnary_5fcong_5frhs s3 v2 v8 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v8 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v20 dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with Store.apply_mk_rep s4 v20 v21 _ _ hinv4 h64 h_v20 h_v21 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying dropping h_v20 h_v21 hinv4 s4 v20 v21
  case_done hinv5 hG with h_v22 in EoCases.__mk_nary_cong_rhs.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18

theorem case_1_eo__24mk_5fnary_5fcong_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fnary_5fcong_5frhs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_nary_cong_rhs.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_nary_cong_rhs.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fnary_5fcong_5frhs
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_nary_cong_rhs.case_1
  case_done hinv1 hG with h_a0 in EoCases.__mk_nary_cong_rhs.case_1 using hn_a0 hn_a1

/-- logos's fall-through helpers of `__mk_nary_cong_rhs`, each the program's cases from its first on. -/
theorem eo__24mk_5fnary_5fcong_5frhs.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___mk_nary_cong_rhs x_a0 x_a1 =
      firstSome [EoCases.__mk_nary_cong_rhs.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___mk_nary_cong_rhs
  unfold EoCases.__mk_nary_cong_rhs.case_1
  logos_eq_deep

/-- logos's `__mk_nary_cong_rhs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fnary_5fcong_5frhs.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_nary_cong_rhs x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_nary_cong_rhs.case_0 x_a0 x_a1, EoCases.__mk_nary_cong_rhs.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_nary_cong_rhs
  unfold EoCases.__mk_nary_cong_rhs.case_0
  have hn := eo__24mk_5fnary_5fcong_5frhs.helper_1
  logos_eq_deep

theorem body_eo__24mk_5fnary_5fcong_5frhs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fnary_5fcong_5frhs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_nary_cong_rhs x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fnary_5fcong_5frhs.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fnary_5fcong_5frhs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fnary_5fcong_5frhs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fnary_5fcong_5frhs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_nary_cong_rhs.case_0 EoCases.__mk_nary_cong_rhs.case_1

theorem eo__24mk_5fnary_5fcong_5frhs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fnary_5fcong_5frhs.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fnary_5fcong_5frhs
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 966#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5fnary_5fcong_5frhs s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_nary_cong_rhs x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_966 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_966 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fnary_5fcong_5frhs_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fquant_5fmerge_5fprenex_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fquant_5fmerge_5fprenex s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_quant_merge_prenex.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__mk_quant_merge_prenex.case_0 x_a0 x_a1 x_a2 = some (__mk_quant_merge_prenex y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__mk_quant_merge_prenex.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fquant_5fmerge_5fprenex
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_quant_merge_prenex.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_quant_merge_prenex.case_0
  pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__mk_quant_merge_prenex.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_a1 h_v1 h_v4 v1 v4
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s1 e_v7 (by rw [he_v7]; rfl) h_v6 h_a2 h_v5 hinv1 h64 (hG.rem hrem) (by not_left_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 dropping h_a2 h_v5 h_v6 he_v7 hinv1 e_v7 s1 v5 v6
  case_again hinv2 hG with h_a0 h_v2 h_v7 in EoCases.__mk_quant_merge_prenex.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24mk_5fquant_5fmerge_5fprenex_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fquant_5fmerge_5fprenex s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_quant_merge_prenex.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__mk_quant_merge_prenex.case_1 x_a0 x_a1 x_a2 = some (__mk_quant_merge_prenex y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__mk_quant_merge_prenex.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fquant_5fmerge_5fprenex
  have hG := Store.Grows.refl s
  store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0 h_a2
  store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__mk_quant_merge_prenex.case_1 using hn_a0 hn_a1 hn_a2

/-- logos's fall-through helpers of `__mk_quant_merge_prenex`, each the program's cases from its first on. -/
theorem eo__24mk_5fquant_5fmerge_5fprenex.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___mk_quant_merge_prenex x_a0 x_a1 x_a2 =
      firstSome [EoCases.__mk_quant_merge_prenex.case_1 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___mk_quant_merge_prenex
  unfold EoCases.__mk_quant_merge_prenex.case_1
  logos_eq_deep

/-- logos's `__mk_quant_merge_prenex` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fquant_5fmerge_5fprenex.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_quant_merge_prenex x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_quant_merge_prenex.case_0 x_a0 x_a1 x_a2, EoCases.__mk_quant_merge_prenex.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_quant_merge_prenex
  unfold EoCases.__mk_quant_merge_prenex.case_0
  have hn := eo__24mk_5fquant_5fmerge_5fprenex.helper_1
  logos_eq_deep

theorem step_eo__24mk_5fquant_5fmerge_5fprenex_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24mk_5fquant_5fmerge_5fprenex s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__mk_quant_merge_prenex x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __mk_quant_merge_prenex x_a0 x_a1 x_a2 = __mk_quant_merge_prenex y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fquant_5fmerge_5fprenex.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24mk_5fquant_5fmerge_5fprenex
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with case_0_eo__24mk_5fquant_5fmerge_5fprenex_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with case_1_eo__24mk_5fquant_5fmerge_5fprenex_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_quant_merge_prenex.case_0 EoCases.__mk_quant_merge_prenex.case_1

theorem body_eo__24mk_5fquant_5fmerge_5fprenex_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fquant_5fmerge_5fprenex s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_quant_merge_prenex x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24mk_5fquant_5fmerge_5fprenex s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_quant_merge_prenex x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24mk_5fquant_5fmerge_5fprenex body_eo__24mk_5fquant_5fmerge_5fprenex_loop
  step with step_eo__24mk_5fquant_5fmerge_5fprenex_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, hnext, hrep0, hrep1, hrep2, heq⟩ := hr
      simp only
      have hlen : next.length = 3 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 s1 y0 y1 y2 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2
      unfold body_eo__24mk_5fquant_5fmerge_5fprenex at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24mk_5fquant_5fmerge_5fprenex_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fquant_5fmerge_5fprenex.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fquant_5fmerge_5fprenex
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 967#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5fquant_5fmerge_5fprenex s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_quant_merge_prenex x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_967 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_967 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fquant_5fmerge_5fprenex_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fquant_5fminiscope_5fand_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fquant_5fminiscope_5fand s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_quant_miniscope_and.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_quant_miniscope_and.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fquant_5fminiscope_5fand
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_quant_miniscope_and.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_quant_miniscope_and.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_quant_miniscope_and.case_0
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_forall.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 a0 _ _ hinv3 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v7 dropping h_v5 h_v9 hinv4 s4 v5 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with ih.eo__24mk_5fquant_5fminiscope_5fand s6 a0 v2 _ _ hinv6 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v11 dropping h_a0 h_v2 hinv6 s6 v2
  store_step with Store.apply_mk_rep s7 v11 v12 _ _ hinv7 h64 h_v11 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v11 h_v12 hinv7 s7 v11 v12
  case_done hinv8 hG with h_v13 in EoCases.__mk_quant_miniscope_and.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24mk_5fquant_5fminiscope_5fand_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fquant_5fminiscope_5fand s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_quant_miniscope_and.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_quant_miniscope_and.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fquant_5fminiscope_5fand
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_quant_miniscope_and.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__mk_quant_miniscope_and.case_1 using hn_a0 hn_a1

/-- logos's `__mk_quant_miniscope_and` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fquant_5fminiscope_5fand.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_quant_miniscope_and x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_quant_miniscope_and.case_0 x_a0 x_a1, EoCases.__mk_quant_miniscope_and.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_quant_miniscope_and
  unfold EoCases.__mk_quant_miniscope_and.case_0 EoCases.__mk_quant_miniscope_and.case_1
  logos_eq

theorem body_eo__24mk_5fquant_5fminiscope_5fand_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fquant_5fminiscope_5fand s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_quant_miniscope_and x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fquant_5fminiscope_5fand.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fquant_5fminiscope_5fand
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fquant_5fminiscope_5fand_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fquant_5fminiscope_5fand_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_quant_miniscope_and.case_0 EoCases.__mk_quant_miniscope_and.case_1

theorem eo__24mk_5fquant_5fminiscope_5fand_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fquant_5fminiscope_5fand.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fquant_5fminiscope_5fand
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 968#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5fquant_5fminiscope_5fand s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_quant_miniscope_and x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_968 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_968 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fquant_5fminiscope_5fand_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fquant_5fvar_5felim_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fquant_5fvar_5felim_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_quant_var_elim_eq.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_quant_var_elim_eq.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fquant_5fvar_5felim_5feq
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_quant_var_elim_eq.case_0
  store_step with CtorSpec.eo_not.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__mk_quant_var_elim_eq.case_0
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__mk_quant_var_elim_eq.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_quant_var_elim_eq.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_v6 h_v8 h_v9 dropping h_v1 h_v2 h_v3 h_v5 hinv1 s1 v1 v2 v3 v5
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__mk_quant_var_elim_eq.case_0
  pat_same v9 a0 with h_v9 h_a0 using hinv2 else hinv2 hG in EoCases.__mk_quant_var_elim_eq.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v6 dropping h_v10 h_v8 h_v9 hinv2 s2 v10 v8 v9
  store_step with Store.apply_rep s3 v11 a0 _ _ hinv3 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a0 h_v6 dropping h_v11 hinv3 s3 v11
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s4 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a0 h_v6 h_v12 dropping hinv4 s4
  store_step with Store.apply_rep s5 v12 v13 _ _ hinv5 h64 h_v12 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_a0 h_v6 dropping h_v12 h_v13 hinv5 s5 v12 v13
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s6 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_a0 h_v6 h_v14 dropping hinv6 s6
  store_step with ih.eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec s7 v6 v14 v15 _ _ _ hinv7 h64 (hG.rem hrem) h_v6 h_v14 h_v15 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_a0 h_v6 dropping h_v14 h_v15 hinv7 s7 v14 v15
  store_step with Store.literal_boolean_spec s8 false hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_a0 h_v6 h_v16 dropping hinv8 s8
  have h_req_v30 := (show requires_0_eo__24mk_5fquant_5fvar_5felim_5feq s9 v16 v17 a0 v6 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24mk_5fquant_5fvar_5felim_5feq
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s9
    req_same v16 v17 with h_v16 h_v17 using hinv9 hG
    req_stuck h_v16 as hq_v16 using hinv9 hG
    store_step with Store.literal_boolean_spec s9 false hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_a0 h_v6 dropping h_v16 h_v17 hinv9 s9 v16 v17
    store_step with Store.literal_boolean_spec s10 false hinv10 h64 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_a0 h_v6 h_v18 dropping hinv10 s10
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_a0 h_v6 h_v18 h_v19 dropping hinv11 s11
    store_step with Store.apply_rep s12 v20 a0 _ _ hinv12 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v6 h_v18 h_v19 dropping h_a0 h_v20 hinv12 s12 v20
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s13 hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v6 h_v18 h_v19 h_v21 dropping hinv13 s13
    store_step with Store.apply_rep s14 v21 v22 _ _ hinv14 h64 h_v21 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v6 h_v18 h_v19 dropping h_v21 h_v22 hinv14 s14 v21 v22
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s15 hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v6 h_v18 h_v19 h_v23 dropping hinv15 s15
    store_step with Store.apply_rep s16 v24 v6 _ _ hinv16 h64 h_v24 h_v6 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v18 h_v19 h_v23 dropping h_v24 h_v6 hinv16 s16 v24 v6
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s17 hinv17 h64 as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_v18 h_v19 h_v23 h_v25 dropping hinv17 s17
    store_step with Store.apply_rep s18 v25 v26 _ _ hinv18 h64 h_v25 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying h_v18 h_v19 h_v23 dropping h_v25 h_v26 hinv18 s18 v25 v26
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s19 hinv19 h64 as ⟨v28, s20, hinv20, h_v28⟩ growing hG carrying h_v18 h_v19 h_v23 h_v27 dropping hinv19 s19
    store_step with ih.eo__24substitute_5fsimul_5frec s20 v18 v19 v23 v27 v28 _ _ _ _ _ hinv20 h64 (hG.rem hrem) h_v18 h_v19 h_v23 h_v27 h_v28 as ⟨v29, s21, hinv21, h_v29⟩ growing hG carrying dropping h_v18 h_v19 h_v23 h_v27 h_v28 hinv20 s20 v18 v19 v23 v27 v28
    req_done hinv21 hG with h_v29 using hq_v16)
  store_step with h_req_v30 as ⟨v30, s22, hinv22, h_v30⟩ growing hG carrying dropping h_a0 h_req_v30 h_v16 h_v17 h_v6 hinv9 s9 v16 v17 v6
  case_done hinv22 hG with h_v30 in EoCases.__mk_quant_var_elim_eq.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v5 hn_v6 hn_v8 hn_v9

theorem case_1_eo__24mk_5fquant_5fvar_5felim_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fquant_5fvar_5felim_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_quant_var_elim_eq.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_quant_var_elim_eq.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fquant_5fvar_5felim_5feq
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_quant_var_elim_eq.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_quant_var_elim_eq.case_1
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_quant_var_elim_eq.case_1
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_quant_var_elim_eq.case_1
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__mk_quant_var_elim_eq.case_1
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__mk_quant_var_elim_eq.case_1
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__mk_quant_var_elim_eq.case_1
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v13 h_v15 h_v16 dropping h_v10 h_v12 h_v8 h_v9 hinv2 s2 v10 v12 v8 v9
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__mk_quant_var_elim_eq.case_1
  pat_same v16 a0 with h_v16 h_a0 using hinv3 else hinv3 hG in EoCases.__mk_quant_var_elim_eq.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v13 dropping h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  store_step with Store.apply_rep s4 v18 a0 _ _ hinv4 h64 h_v18 h_a0 (by ns_tac) (by ns_tac) as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v13 dropping h_v18 hinv4 s4 v18
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s5 hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_a0 h_v2 h_v13 h_v19 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 v20 _ _ hinv6 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_a0 h_v2 h_v13 dropping h_v19 h_v20 hinv6 s6 v19 v20
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s7 hinv7 h64 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_a0 h_v2 h_v13 h_v21 dropping hinv7 s7
  store_step with ih.eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec s8 v13 v21 v22 _ _ _ hinv8 h64 (hG.rem hrem) h_v13 h_v21 h_v22 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_a0 h_v2 h_v13 dropping h_v21 h_v22 hinv8 s8 v21 v22
  store_step with Store.literal_boolean_spec s9 false hinv9 h64 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_a0 h_v2 h_v13 h_v23 dropping hinv9 s9
  have h_req_v38 := (show requires_3_eo__24mk_5fquant_5fvar_5felim_5feq s10 v23 v24 v2 a0 v13 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_3_eo__24mk_5fquant_5fvar_5felim_5feq
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s10
    req_same v23 v24 with h_v23 h_v24 using hinv10 hG
    req_stuck h_v23 as hq_v23 using hinv10 hG
    store_step with Store.literal_boolean_spec s10 false hinv10 h64 as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_a0 h_v2 h_v13 dropping h_v23 h_v24 hinv10 s10 v23 v24
    store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_a0 h_v2 h_v13 h_v25 dropping hinv11 s11
    step as ⟨e_v27, he_v27⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s12 e_v27 (by rw [he_v27]; rfl) h_v26 h_v2 hinv12 h64 (hG.rem hrem) op_not_left_eo_or op_nil_apply_eo_or as ⟨v27, s13, hinv13, h_v27⟩ growing hG carrying h_a0 h_v13 h_v25 dropping h_v2 h_v26 he_v27 hinv12 e_v27 s12 v2 v26
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s13 hinv13 h64 as ⟨v28, s14, hinv14, h_v28⟩ growing hG carrying h_a0 h_v13 h_v25 h_v27 dropping hinv13 s13
    store_step with Store.apply_rep s14 v28 a0 _ _ hinv14 h64 h_v28 h_a0 (by ns_tac) (by ns_tac) as ⟨v29, s15, hinv15, h_v29⟩ growing hG carrying h_v13 h_v25 h_v27 dropping h_a0 h_v28 hinv14 s14 v28
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s15 hinv15 h64 as ⟨v30, s16, hinv16, h_v30⟩ growing hG carrying h_v13 h_v25 h_v27 h_v29 dropping hinv15 s15
    store_step with Store.apply_rep s16 v29 v30 _ _ hinv16 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_v13 h_v25 h_v27 dropping h_v29 h_v30 hinv16 s16 v29 v30
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s17 hinv17 h64 as ⟨v32, s18, hinv18, h_v32⟩ growing hG carrying h_v13 h_v25 h_v27 h_v31 dropping hinv17 s17
    store_step with Store.apply_rep s18 v32 v13 _ _ hinv18 h64 h_v32 h_v13 (by ns_tac) (by ns_tac) as ⟨v33, s19, hinv19, h_v33⟩ growing hG carrying h_v25 h_v27 h_v31 dropping h_v13 h_v32 hinv18 s18 v13 v32
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s19 hinv19 h64 as ⟨v34, s20, hinv20, h_v34⟩ growing hG carrying h_v25 h_v27 h_v31 h_v33 dropping hinv19 s19
    store_step with Store.apply_rep s20 v33 v34 _ _ hinv20 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s21, hinv21, h_v35⟩ growing hG carrying h_v25 h_v27 h_v31 dropping h_v33 h_v34 hinv20 s20 v33 v34
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v36, s22, hinv22, h_v36⟩ growing hG carrying h_v25 h_v27 h_v31 h_v35 dropping hinv21 s21
    store_step with ih.eo__24substitute_5fsimul_5frec s22 v25 v27 v31 v35 v36 _ _ _ _ _ hinv22 h64 (hG.rem hrem) h_v25 h_v27 h_v31 h_v35 h_v36 as ⟨v37, s23, hinv23, h_v37⟩ growing hG carrying dropping h_v25 h_v27 h_v31 h_v35 h_v36 hinv22 s22 v25 v27 v31 v35 v36
    req_done hinv23 hG with h_v37 using hq_v23)
  store_step with h_req_v38 as ⟨v38, s24, hinv24, h_v38⟩ growing hG carrying dropping h_a0 h_req_v38 h_v13 h_v2 h_v23 h_v24 hinv10 s10 v13 v2 v23 v24
  case_done hinv24 hG with h_v38 in EoCases.__mk_quant_var_elim_eq.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v12 hn_v13 hn_v15 hn_v16

/-- logos's fall-through helpers of `__mk_quant_var_elim_eq`, each the program's cases from its first on. -/
theorem eo__24mk_5fquant_5fvar_5felim_5feq.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___mk_quant_var_elim_eq x_a0 x_a1 =
      firstSome [EoCases.__mk_quant_var_elim_eq.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___mk_quant_var_elim_eq
  unfold EoCases.__mk_quant_var_elim_eq.case_1
  logos_eq_deep

/-- logos's `__mk_quant_var_elim_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fquant_5fvar_5felim_5feq.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_quant_var_elim_eq x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_quant_var_elim_eq.case_0 x_a0 x_a1, EoCases.__mk_quant_var_elim_eq.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_quant_var_elim_eq
  unfold EoCases.__mk_quant_var_elim_eq.case_0
  have hn := eo__24mk_5fquant_5fvar_5felim_5feq.helper_1
  logos_eq_deep

theorem body_eo__24mk_5fquant_5fvar_5felim_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fquant_5fvar_5felim_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_quant_var_elim_eq x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fquant_5fvar_5felim_5feq.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fquant_5fvar_5felim_5feq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fquant_5fvar_5felim_5feq_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fquant_5fvar_5felim_5feq_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_quant_var_elim_eq.case_0 EoCases.__mk_quant_var_elim_eq.case_1

theorem eo__24mk_5fquant_5fvar_5felim_5feq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fquant_5fvar_5felim_5feq.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fquant_5fvar_5felim_5feq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fquant_5fvar_5felim_5feq s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_quant_var_elim_eq x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fquant_5fvar_5felim_5feq_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fre_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fre_5fconcat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_re_concat.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__mk_re_concat.case_0 x_a0 x_a1 = some (__mk_re_concat y0 y1)
      | core.result.Result.Ok none => EoCases.__mk_re_concat.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fre_5fconcat
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_concat.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_re_concat.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_re_concat.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_re_concat.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_re_concat.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a1 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mk_re_concat.case_0
  pat_unapply h_a1 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__mk_re_concat.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__mk_re_concat.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v18 h_v19 dropping h_a1 h_v11 h_v13 h_v15 hinv2 s2 v11 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__mk_re_concat.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s3 hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v19 dropping h_v18 h_v20 hinv3 s3 v18 v20
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v19 h_v21 dropping hinv4 s4
  store_step with Store.apply_rep s5 v22 v12 _ _ hinv5 h64 h_v22 h_v12 (by ns_tac) (by ns_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v9 h_v16 h_v19 h_v21 dropping h_v12 h_v22 hinv5 s5 v12 v22
  store_step with Store.apply_rep s6 v23 v19 _ _ hinv6 h64 h_v23 h_v19 (by ns_tac) (by ns_tac) as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v9 h_v16 h_v21 dropping h_v19 h_v23 hinv6 s6 v19 v23
  store_step with Store.apply_rep s7 v21 v24 _ _ hinv7 h64 h_v21 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_v2 h_v9 h_v16 dropping h_v21 h_v24 hinv7 s7 v21 v24
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s8 hinv8 h64 as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_v2 h_v9 h_v16 h_v25 dropping hinv8 s8
  store_step with Store.apply_rep s9 v26 v9 _ _ hinv9 h64 h_v26 h_v9 (by ns_tac) (by ns_tac) as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying h_v2 h_v16 h_v25 dropping h_v26 h_v9 hinv9 s9 v26 v9
  store_step with Store.apply_rep s10 v27 v16 _ _ hinv10 h64 h_v27 h_v16 (by ns_tac) (by ns_tac) as ⟨v28, s11, hinv11, h_v28⟩ growing hG carrying h_v2 h_v25 dropping h_v16 h_v27 hinv10 s10 v16 v27
  store_step with Store.apply_rep s11 v25 v28 _ _ hinv11 h64 h_v25 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s12, hinv12, h_v29⟩ growing hG carrying h_v2 dropping h_v25 h_v28 hinv11 s11 v25 v28
  case_again hinv12 hG with h_v2 h_v29 in EoCases.__mk_re_concat.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19

theorem case_1_eo__24mk_5fre_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fre_5fconcat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__mk_re_concat.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__mk_re_concat.case_1 x_a0 x_a1 = some (__mk_re_concat y0 y1)
      | core.result.Result.Ok none => EoCases.__mk_re_concat.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fre_5fconcat
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_re_concat.case_1
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__mk_re_concat.case_1
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__mk_re_concat.case_1
  store_step with CtorSpec.eo_str_2ein_5fre.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v3 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__mk_re_concat.case_1
  store_step with CtorSpec.eo_str_2ein_5fre.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v3 h_v6 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v6 _ _ hinv3 h64 h_v8 h_v6 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v3 dropping h_v6 h_v8 hinv3 s3 v6 v8
  store_step with Store.apply_rep s4 v9 v3 _ _ hinv4 h64 h_v9 h_v3 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v3 h_v9 hinv4 s4 v3 v9
  case_done hinv5 hG with h_v10 in EoCases.__mk_re_concat.case_1 using hn_a0 hn_a1 hn_v2 hn_v3 hn_v5 hn_v6

/-- logos's `__mk_re_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fre_5fconcat.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_re_concat x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_re_concat.case_0 x_a0 x_a1, EoCases.__mk_re_concat.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_re_concat
  unfold EoCases.__mk_re_concat.case_0 EoCases.__mk_re_concat.case_1
  logos_eq

theorem step_eo__24mk_5fre_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24mk_5fre_5fconcat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__mk_re_concat x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __mk_re_concat x_a0 x_a1 = __mk_re_concat y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fre_5fconcat.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24mk_5fre_5fconcat
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24mk_5fre_5fconcat_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24mk_5fre_5fconcat_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_re_concat.case_0 EoCases.__mk_re_concat.case_1

theorem body_eo__24mk_5fre_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fre_5fconcat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_re_concat x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24mk_5fre_5fconcat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_re_concat x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24mk_5fre_5fconcat body_eo__24mk_5fre_5fconcat_loop
  step with step_eo__24mk_5fre_5fconcat_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24mk_5fre_5fconcat at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24mk_5fre_5fconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fre_5fconcat.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fre_5fconcat
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 970#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mk_5fre_5fconcat s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_re_concat x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_970 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_970 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fre_5fconcat_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2610000 in
theorem case_0_eo__24mk_5fre_5funfold_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fre_5funfold_5fneg s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_re_unfold_neg.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_re_unfold_neg.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fre_5funfold_5fneg
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_neg.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_neg.case_0
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 a0 _ _ hinv4 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 h_v7 dropping hinv5 s5
  store_step with Store.apply_rep s6 v7 v8 _ _ hinv6 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_v7 h_v8 hinv6 s6 v7 v8
  store_step with Store.apply_rep s7 v5 v9 _ _ hinv7 h64 h_v5 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v5 h_v9 hinv7 s7 v5 v9
  store_step with Store.apply_rep s8 v4 v10 _ _ hinv8 h64 h_v4 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_v2 dropping h_v10 h_v4 hinv8 s8 v10 v4
  store_step with CtorSpec.eo_and.constant s9 hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 h_v2 h_v11 dropping hinv9 s9
  store_step with CtorSpec.eo_forall.constant s10 hinv10 h64 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 dropping hinv10 s10
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s11 hinv11 h64 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 dropping hinv11 s11
  step as ⟨e_v15, he_v15⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s12 _ _ rfl hinv12 h64 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 h_v14 dropping hinv12 s12
  replace h_v15 := Represents.rep_of_eq h_v15 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v15]; decide)
  store_step with CtorSpec.eo_Int.constant s13 hinv13 h64 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 h_v14 h_v15 dropping he_v15 hinv13 e_v15 s13
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s14 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 h_v14 dropping h_v15 h_v16 he_v17 hinv14 e_v17 s14 v15 v16
  store_step with Store.apply_rep s15 v14 v17 _ _ hinv15 h64 h_v14 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 dropping h_v14 h_v17 hinv15 s15 v14 v17
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 h_v18 dropping hinv16 s16
  store_step with Store.apply_rep s17 v18 v19 _ _ hinv17 h64 h_v18 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v13 dropping h_v18 h_v19 hinv17 s17 v18 v19
  store_step with Store.apply_rep s18 v13 v20 _ _ hinv18 h64 h_v13 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 dropping h_v13 h_v20 hinv18 s18 v13 v20
  store_step with CtorSpec.eo_or.constant s19 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 dropping hinv19 s19
  store_step with CtorSpec.eo__3c_3d.constant s20 hinv20 h64 as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 dropping hinv20 s20
  step as ⟨e_v24, he_v24⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s21 _ _ rfl hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 h_v23 dropping hinv21 s21
  replace h_v24 := Represents.rep_of_eq h_v24 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v24]; decide)
  store_step with CtorSpec.eo_Int.constant s22 hinv22 h64 as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 h_v23 h_v24 dropping he_v24 hinv22 e_v24 s22
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s23 e_v26 (by rw [he_v26]; rfl) h_v24 h_v25 hinv23 h64 as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 h_v23 dropping h_v24 h_v25 he_v26 hinv23 e_v26 s23 v24 v25
  store_step with Store.apply_rep s24 v23 v26 _ _ hinv24 h64 h_v23 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 dropping h_v23 h_v26 hinv24 s24 v23 v26
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 h_v27 dropping hinv25 s25
  store_step with Store.apply_rep s26 v27 v28 _ _ hinv26 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v22 dropping h_v27 h_v28 hinv26 s26 v27 v28
  store_step with Store.apply_rep s27 v22 v29 _ _ hinv27 h64 h_v22 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 dropping h_v22 h_v29 hinv27 s27 v22 v29
  store_step with CtorSpec.eo_or.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 dropping hinv28 s28
  store_step with CtorSpec.eo__3c.constant s29 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 dropping hinv29 s29
  store_step with CtorSpec.eo_str_2elen.constant s30 hinv30 h64 as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 h_v32 dropping hinv30 s30
  store_step with Store.apply_rep s31 v33 a0 _ _ hinv31 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 h_v32 dropping h_v33 hinv31 s31 v33
  store_step with Store.apply_rep s32 v32 v34 _ _ hinv32 h64 h_v32 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 dropping h_v32 h_v34 hinv32 s32 v32 v34
  step as ⟨e_v36, he_v36⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s33 _ _ rfl hinv33 h64 as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 h_v35 dropping hinv33 s33
  replace h_v36 := Represents.rep_of_eq h_v36 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v36]; decide)
  store_step with CtorSpec.eo_Int.constant s34 hinv34 h64 as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 h_v35 h_v36 dropping he_v36 hinv34 e_v36 s34
  step as ⟨e_v38, he_v38⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s35 e_v38 (by rw [he_v38]; rfl) h_v36 h_v37 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 h_v35 dropping h_v36 h_v37 he_v38 hinv35 e_v38 s35 v36 v37
  store_step with Store.apply_rep s36 v35 v38 _ _ hinv36 h64 h_v35 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v31 dropping h_v35 h_v38 hinv36 s36 v35 v38
  store_step with Store.apply_rep s37 v31 v39 _ _ hinv37 h64 h_v31 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 dropping h_v31 h_v39 hinv37 s37 v31 v39
  store_step with CtorSpec.eo_or.constant s38 hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 dropping hinv38 s38
  store_step with CtorSpec.eo_not.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 dropping hinv39 s39
  store_step with CtorSpec.eo_str_2ein_5fre.constant s40 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 dropping hinv40 s40
  store_step with CtorSpec.eo_str_2esubstr.constant s41 hinv41 h64 as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 dropping hinv41 s41
  store_step with Store.apply_rep s42 v44 a0 _ _ hinv42 h64 h_v44 h_a0 (by ns_tac) (by ns_tac) as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 dropping h_v44 hinv42 s42 v44
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s43 0#u32 (0) (by scalar_tac) hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 h_v45 dropping hinv43 s43
  store_step with Store.apply_rep s44 v45 v46 _ _ hinv44 h64 h_v45 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 dropping h_v45 h_v46 hinv44 s44 v45 v46
  step as ⟨e_v48, he_v48⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s45 _ _ rfl hinv45 h64 as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 h_v47 dropping hinv45 s45
  replace h_v48 := Represents.rep_of_eq h_v48 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v48]; decide)
  store_step with CtorSpec.eo_Int.constant s46 hinv46 h64 as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 h_v47 h_v48 dropping he_v48 hinv46 e_v48 s46
  step as ⟨e_v50, he_v50⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s47 e_v50 (by rw [he_v50]; rfl) h_v48 h_v49 hinv47 h64 as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 h_v47 dropping h_v48 h_v49 he_v50 hinv47 e_v50 s47 v48 v49
  store_step with Store.apply_rep s48 v47 v50 _ _ hinv48 h64 h_v47 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 h_v43 dropping h_v47 h_v50 hinv48 s48 v47 v50
  store_step with Store.apply_rep s49 v43 v51 _ _ hinv49 h64 h_v43 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 dropping h_v43 h_v51 hinv49 s49 v43 v51
  store_step with Store.apply_rep s50 v52 v2 _ _ hinv50 h64 h_v52 h_v2 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 h_v42 dropping h_v52 hinv50 s50 v52
  store_step with Store.apply_rep s51 v42 v53 _ _ hinv51 h64 h_v42 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v41 dropping h_v42 h_v53 hinv51 s51 v42 v53
  store_step with Store.apply_rep s52 v41 v54 _ _ hinv52 h64 h_v41 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 dropping h_v41 h_v54 hinv52 s52 v41 v54
  store_step with CtorSpec.eo_or.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo_not.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo_str_2ein_5fre.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2esubstr.constant s56 hinv56 h64 as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 dropping hinv56 s56
  store_step with Store.apply_rep s57 v59 a0 _ _ hinv57 h64 h_v59 h_a0 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 dropping h_v59 hinv57 s57 v59
  step as ⟨e_v61, he_v61⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s58 _ _ rfl hinv58 h64 as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v60 dropping hinv58 s58
  replace h_v61 := Represents.rep_of_eq h_v61 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v61]; decide)
  store_step with CtorSpec.eo_Int.constant s59 hinv59 h64 as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v60 h_v61 dropping he_v61 hinv59 e_v61 s59
  step as ⟨e_v63, he_v63⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s60 e_v63 (by rw [he_v63]; rfl) h_v61 h_v62 hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v60 dropping h_v61 h_v62 he_v63 hinv60 e_v63 s60 v61 v62
  store_step with Store.apply_rep s61 v60 v63 _ _ hinv61 h64 h_v60 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 dropping h_v60 h_v63 hinv61 s61 v60 v63
  store_step with CtorSpec.eo__2d.constant s62 hinv62 h64 as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 dropping hinv62 s62
  store_step with CtorSpec.eo_str_2elen.constant s63 hinv63 h64 as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 h_v65 dropping hinv63 s63
  store_step with Store.apply_rep s64 v66 a0 _ _ hinv64 h64 h_v66 h_a0 (by ns_tac) (by ns_tac) as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 h_v65 dropping h_a0 h_v66 hinv64 s64 v66
  store_step with Store.apply_rep s65 v65 v67 _ _ hinv65 h64 h_v65 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 dropping h_v65 h_v67 hinv65 s65 v65 v67
  step as ⟨e_v69, he_v69⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s66 _ _ rfl hinv66 h64 as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 h_v68 dropping hinv66 s66
  replace h_v69 := Represents.rep_of_eq h_v69 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v69]; decide)
  store_step with CtorSpec.eo_Int.constant s67 hinv67 h64 as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 h_v68 h_v69 dropping he_v69 hinv67 e_v69 s67
  step as ⟨e_v71, he_v71⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s68 e_v71 (by rw [he_v71]; rfl) h_v69 h_v70 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 h_v68 dropping h_v69 h_v70 he_v71 hinv68 e_v71 s68 v69 v70
  store_step with Store.apply_rep s69 v68 v71 _ _ hinv69 h64 h_v68 h_v71 (by ns_tac) (by ns_tac) as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 h_v64 dropping h_v68 h_v71 hinv69 s69 v68 v71
  store_step with Store.apply_rep s70 v64 v72 _ _ hinv70 h64 h_v64 h_v72 (by ns_tac) (by ns_tac) as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v58 dropping h_v64 h_v72 hinv70 s70 v64 v72
  store_step with Store.apply_rep s71 v58 v73 _ _ hinv71 h64 h_v58 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 dropping h_v58 h_v73 hinv71 s71 v58 v73
  store_step with CtorSpec.eo_re_2e_2a.constant s72 hinv72 h64 as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v2 h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v74 dropping hinv72 s72
  store_step with Store.apply_rep s73 v75 v2 _ _ hinv73 h64 h_v75 h_v2 (by ns_tac) (by ns_tac) as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 h_v74 dropping h_v2 h_v75 hinv73 s73 v2 v75
  store_step with Store.apply_rep s74 v74 v76 _ _ hinv74 h64 h_v74 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 h_v57 dropping h_v74 h_v76 hinv74 s74 v74 v76
  store_step with Store.apply_rep s75 v57 v77 _ _ hinv75 h64 h_v57 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v56 dropping h_v57 h_v77 hinv75 s75 v57 v77
  store_step with Store.apply_rep s76 v56 v78 _ _ hinv76 h64 h_v56 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 dropping h_v56 h_v78 hinv76 s76 v56 v78
  store_step with Store.literal_boolean_spec s77 false hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 h_v79 dropping hinv77 s77
  store_step with Store.apply_rep s78 v79 v80 _ _ hinv78 h64 h_v79 h_v80 (by ns_tac) (by ns_tac) as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 h_v55 dropping h_v79 h_v80 hinv78 s78 v79 v80
  store_step with Store.apply_rep s79 v55 v81 _ _ hinv79 h64 h_v55 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 h_v40 dropping h_v55 h_v81 hinv79 s79 v55 v81
  store_step with Store.apply_rep s80 v40 v82 _ _ hinv80 h64 h_v40 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v11 h_v12 h_v21 h_v30 dropping h_v40 h_v82 hinv80 s80 v40 v82
  store_step with Store.apply_rep s81 v30 v83 _ _ hinv81 h64 h_v30 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v11 h_v12 h_v21 dropping h_v30 h_v83 hinv81 s81 v30 v83
  store_step with Store.apply_rep s82 v21 v84 _ _ hinv82 h64 h_v21 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v11 h_v12 dropping h_v21 h_v84 hinv82 s82 v21 v84
  store_step with Store.apply_rep s83 v12 v85 _ _ hinv83 h64 h_v12 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v11 dropping h_v12 h_v85 hinv83 s83 v12 v85
  store_step with Store.literal_boolean_spec s84 true hinv84 h64 as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v11 h_v86 dropping hinv84 s84
  store_step with Store.apply_rep s85 v86 v87 _ _ hinv85 h64 h_v86 h_v87 (by ns_tac) (by ns_tac) as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v11 dropping h_v86 h_v87 hinv85 s85 v86 v87
  store_step with Store.apply_rep s86 v11 v88 _ _ hinv86 h64 h_v11 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying dropping h_v11 h_v88 hinv86 s86 v11 v88
  case_done hinv87 hG with h_v89 in EoCases.__mk_re_unfold_neg.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

set_option maxHeartbeats 2220000 in
theorem case_1_eo__24mk_5fre_5funfold_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fre_5funfold_5fneg s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_re_unfold_neg.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_re_unfold_neg.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fre_5funfold_5fneg
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_neg.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_neg.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_neg.case_1
  store_step with CtorSpec.eo_forall.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  replace h_v9 := Represents.rep_of_eq h_v9 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v9]; decide)
  store_step with CtorSpec.eo_Int.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 h_v8 h_v9 dropping he_v9 hinv4 e_v9 s4
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s5 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 h_v8 dropping h_v10 h_v9 he_v11 hinv5 e_v11 s5 v10 v9
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v12 v13 _ _ hinv8 h64 h_v12 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 dropping h_v12 h_v13 hinv8 s8 v12 v13
  store_step with Store.apply_rep s9 v7 v14 _ _ hinv9 h64 h_v7 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v14 h_v7 hinv9 s9 v14 v7
  store_step with CtorSpec.eo_or.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 dropping hinv10 s10
  store_step with CtorSpec.eo__3c.constant s11 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 dropping hinv11 s11
  step as ⟨e_v18, he_v18⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s12 _ _ rfl hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 h_v17 dropping hinv12 s12
  replace h_v18 := Represents.rep_of_eq h_v18 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v18]; decide)
  store_step with CtorSpec.eo_Int.constant s13 hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 h_v17 h_v18 dropping he_v18 hinv13 e_v18 s13
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s14 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 h_v17 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
  store_step with Store.apply_rep s15 v17 v20 _ _ hinv15 h64 h_v17 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 dropping h_v17 h_v20 hinv15 s15 v17 v20
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by scalar_tac) hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 h_v21 dropping hinv16 s16
  store_step with Store.apply_rep s17 v21 v22 _ _ hinv17 h64 h_v21 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v16 dropping h_v21 h_v22 hinv17 s17 v21 v22
  store_step with Store.apply_rep s18 v16 v23 _ _ hinv18 h64 h_v16 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 dropping h_v16 h_v23 hinv18 s18 v16 v23
  store_step with CtorSpec.eo_or.constant s19 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 dropping hinv19 s19
  store_step with CtorSpec.eo__3c.constant s20 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 dropping hinv20 s20
  store_step with CtorSpec.eo_str_2elen.constant s21 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 h_v26 dropping hinv21 s21
  store_step with Store.apply_rep s22 v27 a0 _ _ hinv22 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 h_v26 dropping h_v27 hinv22 s22 v27
  store_step with Store.apply_rep s23 v26 v28 _ _ hinv23 h64 h_v26 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 dropping h_v26 h_v28 hinv23 s23 v26 v28
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s24 _ _ rfl hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 h_v29 dropping hinv24 s24
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s25 hinv25 h64 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 h_v29 h_v30 dropping he_v30 hinv25 e_v30 s25
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s26 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 h_v29 dropping h_v30 h_v31 he_v32 hinv26 e_v32 s26 v30 v31
  store_step with Store.apply_rep s27 v29 v32 _ _ hinv27 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v25 dropping h_v29 h_v32 hinv27 s27 v29 v32
  store_step with Store.apply_rep s28 v25 v33 _ _ hinv28 h64 h_v25 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 dropping h_v25 h_v33 hinv28 s28 v25 v33
  store_step with CtorSpec.eo_or.constant s29 hinv29 h64 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 dropping hinv29 s29
  store_step with CtorSpec.eo_not.constant s30 hinv30 h64 as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 dropping hinv30 s30
  store_step with CtorSpec.eo_str_2ein_5fre.constant s31 hinv31 h64 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 dropping hinv31 s31
  store_step with CtorSpec.eo_str_2esubstr.constant s32 hinv32 h64 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 dropping hinv32 s32
  store_step with Store.apply_rep s33 v38 a0 _ _ hinv33 h64 h_v38 h_a0 (by ns_tac) (by ns_tac) as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 dropping h_v38 hinv33 s33 v38
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s34 0#u32 (0) (by scalar_tac) hinv34 h64 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 h_v39 dropping hinv34 s34
  store_step with Store.apply_rep s35 v39 v40 _ _ hinv35 h64 h_v39 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 dropping h_v39 h_v40 hinv35 s35 v39 v40
  step as ⟨e_v42, he_v42⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s36 _ _ rfl hinv36 h64 as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 h_v41 dropping hinv36 s36
  replace h_v42 := Represents.rep_of_eq h_v42 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v42]; decide)
  store_step with CtorSpec.eo_Int.constant s37 hinv37 h64 as ⟨v43, s38, hinv38, h_v43⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 h_v41 h_v42 dropping he_v42 hinv37 e_v42 s37
  step as ⟨e_v44, he_v44⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s38 e_v44 (by rw [he_v44]; rfl) h_v42 h_v43 hinv38 h64 as ⟨v44, s39, hinv39, h_v44⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 h_v41 dropping h_v42 h_v43 he_v44 hinv38 e_v44 s38 v42 v43
  store_step with Store.apply_rep s39 v41 v44 _ _ hinv39 h64 h_v41 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s40, hinv40, h_v45⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 h_v37 dropping h_v41 h_v44 hinv39 s39 v41 v44
  store_step with Store.apply_rep s40 v37 v45 _ _ hinv40 h64 h_v37 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s41, hinv41, h_v46⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v24 h_v34 h_v35 h_v36 dropping h_v37 h_v45 hinv40 s40 v37 v45
  store_step with Store.apply_rep s41 v46 v5 _ _ hinv41 h64 h_v46 h_v5 (by ns_tac) (by ns_tac) as ⟨v47, s42, hinv42, h_v47⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v35 h_v36 dropping h_v46 h_v5 hinv41 s41 v46 v5
  store_step with Store.apply_rep s42 v36 v47 _ _ hinv42 h64 h_v36 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s43, hinv43, h_v48⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v35 dropping h_v36 h_v47 hinv42 s42 v36 v47
  store_step with Store.apply_rep s43 v35 v48 _ _ hinv43 h64 h_v35 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s44, hinv44, h_v49⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 dropping h_v35 h_v48 hinv43 s43 v35 v48
  store_step with CtorSpec.eo_or.constant s44 hinv44 h64 as ⟨v50, s45, hinv45, h_v50⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 dropping hinv44 s44
  store_step with CtorSpec.eo_not.constant s45 hinv45 h64 as ⟨v51, s46, hinv46, h_v51⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 dropping hinv45 s45
  store_step with CtorSpec.eo_str_2ein_5fre.constant s46 hinv46 h64 as ⟨v52, s47, hinv47, h_v52⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 dropping hinv46 s46
  store_step with CtorSpec.eo_str_2esubstr.constant s47 hinv47 h64 as ⟨v53, s48, hinv48, h_v53⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 dropping hinv47 s47
  store_step with Store.apply_rep s48 v53 a0 _ _ hinv48 h64 h_v53 h_a0 (by ns_tac) (by ns_tac) as ⟨v54, s49, hinv49, h_v54⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 dropping h_v53 hinv48 s48 v53
  step as ⟨e_v55, he_v55⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s49 _ _ rfl hinv49 h64 as ⟨v55, s50, hinv50, h_v55⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v54 dropping hinv49 s49
  replace h_v55 := Represents.rep_of_eq h_v55 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v55]; decide)
  store_step with CtorSpec.eo_Int.constant s50 hinv50 h64 as ⟨v56, s51, hinv51, h_v56⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v54 h_v55 dropping he_v55 hinv50 e_v55 s50
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s51 e_v57 (by rw [he_v57]; rfl) h_v55 h_v56 hinv51 h64 as ⟨v57, s52, hinv52, h_v57⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v54 dropping h_v55 h_v56 he_v57 hinv51 e_v57 s51 v55 v56
  store_step with Store.apply_rep s52 v54 v57 _ _ hinv52 h64 h_v54 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s53, hinv53, h_v58⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 dropping h_v54 h_v57 hinv52 s52 v54 v57
  store_step with CtorSpec.eo__2d.constant s53 hinv53 h64 as ⟨v59, s54, hinv54, h_v59⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 dropping hinv53 s53
  store_step with CtorSpec.eo_str_2elen.constant s54 hinv54 h64 as ⟨v60, s55, hinv55, h_v60⟩ growing hG carrying h_a0 h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 h_v59 dropping hinv54 s54
  store_step with Store.apply_rep s55 v60 a0 _ _ hinv55 h64 h_v60 h_a0 (by ns_tac) (by ns_tac) as ⟨v61, s56, hinv56, h_v61⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 h_v59 dropping h_a0 h_v60 hinv55 s55 v60
  store_step with Store.apply_rep s56 v59 v61 _ _ hinv56 h64 h_v59 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s57, hinv57, h_v62⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 dropping h_v59 h_v61 hinv56 s56 v59 v61
  step as ⟨e_v63, he_v63⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s57 _ _ rfl hinv57 h64 as ⟨v63, s58, hinv58, h_v63⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 h_v62 dropping hinv57 s57
  replace h_v63 := Represents.rep_of_eq h_v63 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v63]; decide)
  store_step with CtorSpec.eo_Int.constant s58 hinv58 h64 as ⟨v64, s59, hinv59, h_v64⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 h_v62 h_v63 dropping he_v63 hinv58 e_v63 s58
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s59 e_v65 (by rw [he_v65]; rfl) h_v63 h_v64 hinv59 h64 as ⟨v65, s60, hinv60, h_v65⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 h_v62 dropping h_v63 h_v64 he_v65 hinv59 e_v65 s59 v63 v64
  store_step with Store.apply_rep s60 v62 v65 _ _ hinv60 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s61, hinv61, h_v66⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 h_v58 dropping h_v62 h_v65 hinv60 s60 v62 v65
  store_step with Store.apply_rep s61 v58 v66 _ _ hinv61 h64 h_v58 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s62, hinv62, h_v67⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v52 dropping h_v58 h_v66 hinv61 s61 v58 v66
  store_step with Store.apply_rep s62 v52 v67 _ _ hinv62 h64 h_v52 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s63, hinv63, h_v68⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 dropping h_v52 h_v67 hinv62 s62 v52 v67
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s63 hinv63 h64 as ⟨v69, s64, hinv64, h_v69⟩ growing hG carrying h_v2 h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v68 dropping hinv63 s63
  step as ⟨e_v70, he_v70⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s64 e_v70 (by rw [he_v70]; rfl) h_v69 h_v2 hinv64 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v70, s65, hinv65, h_v70⟩ growing hG carrying h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 h_v68 dropping h_v2 h_v69 he_v70 hinv64 e_v70 s64 v2 v69
  store_step with Store.apply_mk_rep s65 v68 v70 _ _ hinv65 h64 h_v68 h_v70 as ⟨v71, s66, hinv66, h_v71⟩ growing hG carrying h_v15 h_v24 h_v34 h_v49 h_v50 h_v51 dropping h_v68 h_v70 hinv65 s65 v68 v70
  store_step with Store.apply_mk_rep s66 v51 v71 _ _ hinv66 h64 h_v51 h_v71 as ⟨v72, s67, hinv67, h_v72⟩ growing hG carrying h_v15 h_v24 h_v34 h_v49 h_v50 dropping h_v51 h_v71 hinv66 s66 v51 v71
  store_step with Store.apply_mk_rep s67 v50 v72 _ _ hinv67 h64 h_v50 h_v72 as ⟨v73, s68, hinv68, h_v73⟩ growing hG carrying h_v15 h_v24 h_v34 h_v49 dropping h_v50 h_v72 hinv67 s67 v50 v72
  store_step with Store.literal_boolean_spec s68 false hinv68 h64 as ⟨v74, s69, hinv69, h_v74⟩ growing hG carrying h_v15 h_v24 h_v34 h_v49 h_v73 dropping hinv68 s68
  store_step with Store.apply_mk_rep s69 v73 v74 _ _ hinv69 h64 h_v73 h_v74 as ⟨v75, s70, hinv70, h_v75⟩ growing hG carrying h_v15 h_v24 h_v34 h_v49 dropping h_v73 h_v74 hinv69 s69 v73 v74
  store_step with Store.apply_mk_rep s70 v49 v75 _ _ hinv70 h64 h_v49 h_v75 as ⟨v76, s71, hinv71, h_v76⟩ growing hG carrying h_v15 h_v24 h_v34 dropping h_v49 h_v75 hinv70 s70 v49 v75
  store_step with Store.apply_mk_rep s71 v34 v76 _ _ hinv71 h64 h_v34 h_v76 as ⟨v77, s72, hinv72, h_v77⟩ growing hG carrying h_v15 h_v24 dropping h_v34 h_v76 hinv71 s71 v34 v76
  store_step with Store.apply_mk_rep s72 v24 v77 _ _ hinv72 h64 h_v24 h_v77 as ⟨v78, s73, hinv73, h_v78⟩ growing hG carrying h_v15 dropping h_v24 h_v77 hinv72 s72 v24 v77
  store_step with Store.apply_mk_rep s73 v15 v78 _ _ hinv73 h64 h_v15 h_v78 as ⟨v79, s74, hinv74, h_v79⟩ growing hG carrying dropping h_v15 h_v78 hinv73 s73 v15 v78
  case_done hinv74 hG with h_v79 in EoCases.__mk_re_unfold_neg.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__mk_re_unfold_neg` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fre_5funfold_5fneg.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_re_unfold_neg x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_re_unfold_neg.case_0 x_a0 x_a1, EoCases.__mk_re_unfold_neg.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_re_unfold_neg
  unfold EoCases.__mk_re_unfold_neg.case_0 EoCases.__mk_re_unfold_neg.case_1
  logos_eq

theorem body_eo__24mk_5fre_5funfold_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fre_5funfold_5fneg s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_re_unfold_neg x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fre_5funfold_5fneg.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fre_5funfold_5fneg
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fre_5funfold_5fneg_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fre_5funfold_5fneg_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_re_unfold_neg.case_0 EoCases.__mk_re_unfold_neg.case_1

theorem eo__24mk_5fre_5funfold_5fneg_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fre_5funfold_5fneg.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fre_5funfold_5fneg
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fre_5funfold_5fneg s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_re_unfold_neg x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fre_5funfold_5fneg_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2460000 in
theorem case_0_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_re_unfold_neg_concat_fixed.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_re_unfold_neg_concat_fixed.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_neg_concat_fixed.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_neg_concat_fixed.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_neg_concat_fixed.case_0
  have h_ite_v87 := (show if_6_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed s1 a2 a0 v5 a2 v2 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_6_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_a2 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 v4 v6
      store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 dropping
      store_step with CtorSpec.eo_str_2ein_5fre.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 dropping
      store_step with CtorSpec.eo_str_2esubstr.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 dropping
      store_step with Store.apply_rep s5 v10 a0 _ _ hinv5 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 dropping h_v10 v10
      store_step with CtorSpec.eo__2d.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v11 dropping
      store_step with CtorSpec.eo_str_2elen.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v11 h_v12 dropping
      store_step with Store.apply_rep s8 v13 a0 _ _ hinv8 h64 h_v13 h_a0 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v11 h_v12 dropping h_v13 v13
      store_step with Store.apply_rep s9 v12 v14 _ _ hinv9 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v11 dropping h_v12 h_v14 v12 v14
      store_step with ih.eo__24str_5ffixed_5flen_5fre s10 v5 _ hinv10 h64 (hG.rem hrem) h_v5 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v11 h_v15 dropping
      store_step with Store.apply_mk_rep s11 v15 v16 _ _ hinv11 h64 h_v15 h_v16 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v11 dropping h_v15 h_v16 v15 v16
      store_step with Store.apply_mk_rep s12 v11 v17 _ _ hinv12 h64 h_v11 h_v17 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 dropping h_v11 h_v17 v11 v17
      store_step with ih.eo__24str_5ffixed_5flen_5fre s13 v5 _ hinv13 h64 (hG.rem hrem) h_v5 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 h_v18 dropping
      store_step with Store.apply_mk_rep s14 v18 v19 _ _ hinv14 h64 h_v18 h_v19 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 h_v9 dropping h_v18 h_v19 v18 v19
      store_step with Store.apply_mk_rep s15 v9 v20 _ _ hinv15 h64 h_v9 h_v20 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 dropping h_v20 h_v9 v20 v9
      store_step with Store.apply_mk_rep s16 v21 v5 _ _ hinv16 h64 h_v21 h_v5 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 dropping h_v21 v21
      store_step with Store.apply_mk_rep s17 v8 v22 _ _ hinv17 h64 h_v8 h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 dropping h_v22 h_v8 v22 v8
      store_step with Store.apply_mk_rep s18 v7 v23 _ _ hinv18 h64 h_v7 h_v23 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v23 h_v7 v23 v7
      store_step with CtorSpec.eo_or.constant s19 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 dropping
      store_step with CtorSpec.eo_not.constant s20 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 dropping
      store_step with CtorSpec.eo_str_2ein_5fre.constant s21 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 dropping
      store_step with CtorSpec.eo_str_2esubstr.constant s22 hinv22 h64 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 dropping
      store_step with Store.apply_rep s23 v28 a0 _ _ hinv23 h64 h_v28 h_a0 (by ns_tac) (by ns_tac) as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 dropping h_v28 v28
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by scalar_tac) hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v29 dropping
      store_step with Store.apply_rep s25 v29 v30 _ _ hinv25 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 dropping h_v29 h_v30 v29 v30
      store_step with CtorSpec.eo__2d.constant s26 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v31 dropping
      store_step with CtorSpec.eo_str_2elen.constant s27 hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v31 h_v32 dropping
      store_step with Store.apply_rep s28 v33 a0 _ _ hinv28 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v31 h_v32 dropping h_v33 v33
      store_step with Store.apply_rep s29 v32 v34 _ _ hinv29 h64 h_v32 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v31 dropping h_v32 h_v34 v32 v34
      store_step with ih.eo__24str_5ffixed_5flen_5fre s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v31 h_v35 dropping
      store_step with Store.apply_mk_rep s31 v35 v36 _ _ hinv31 h64 h_v35 h_v36 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 h_v31 dropping h_v35 h_v36 v35 v36
      store_step with Store.apply_mk_rep s32 v31 v37 _ _ hinv32 h64 h_v31 h_v37 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v27 dropping h_v31 h_v37 v31 v37
      store_step with Store.apply_mk_rep s33 v27 v38 _ _ hinv33 h64 h_v27 h_v38 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 dropping h_v27 h_v38 v27 v38
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s34 hinv34 h64 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v24 h_v25 h_v26 h_v39 dropping
      have h_ite_v43 := (show if_0_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed s35 a2 v2 ⦃ r s' => s'.Inv ∧ s35.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s35
        rcases Store.boolean_value_term h_a2 with ⟨hx_41, hbv_41⟩ | ⟨hx_41, hbv_41⟩ | ⟨hx_41, hbv_41⟩
        · ite_branch hbv_41
          store_step with CtorSpec.eo_re_2e_2b_2b.constant s35 hinv35 h64 as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v25 h_v26 h_v39 h_v40 dropping h_a2
          step as ⟨e_v42, he_v42⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s36 e_v42 (by rw [he_v42]; rfl) h_v41 h_v2 hinv36 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v25 h_v26 h_v39 h_v40 dropping h_v41 he_v42 e_v42 v41
          ite_done hinv37 hG with (eo_ite_true_rep _ hx_41 h_v42)
        · ite_branch hbv_41
          ite_done hinv35 hG with (eo_ite_false_rep _ hx_41 h_v2)
        · ite_branch hbv_41
          ite_stuck hinv35 hG with hx_41)
      store_step with h_ite_v43 as ⟨v43, s36, hinv36, h_v43⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v25 h_v26 h_v39 h_v40 dropping h_a2 h_ite_v43
      step as ⟨e_v44, he_v44⟩
      store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s36 e_v44 (by rw [he_v44]; rfl) h_v40 h_v43 hinv36 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v44, s37, hinv37, h_v44⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v25 h_v26 h_v39 dropping h_v40 h_v43 he_v44 e_v44 v40 v43
      store_step with Store.apply_mk_rep s37 v39 v44 _ _ hinv37 h64 h_v39 h_v44 as ⟨v45, s38, hinv38, h_v45⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v25 h_v26 dropping h_v39 h_v44 v39 v44
      store_step with Store.apply_mk_rep s38 v26 v45 _ _ hinv38 h64 h_v26 h_v45 as ⟨v46, s39, hinv39, h_v46⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v25 dropping h_v26 h_v45 hinv38 s38 v26 v45
      store_step with Store.apply_mk_rep s39 v25 v46 _ _ hinv39 h64 h_v25 h_v46 as ⟨v47, s40, hinv40, h_v47⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 dropping h_v25 h_v46 hinv39 s39 v25 v46
      store_step with Store.literal_boolean_spec s40 false hinv40 h64 as ⟨v48, s41, hinv41, h_v48⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 h_v47 dropping hinv40 s40
      store_step with Store.apply_mk_rep s41 v47 v48 _ _ hinv41 h64 h_v47 h_v48 as ⟨v49, s42, hinv42, h_v49⟩ growing hG carrying h_a0 h_v2 h_v5 h_v24 dropping h_v47 h_v48 hinv41 s41 v47 v48
      store_step with Store.apply_mk_rep s42 v24 v49 _ _ hinv42 h64 h_v24 h_v49 as ⟨v50, s43, hinv43, h_v50⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v24 h_v49 hinv42 s42 v24 v49
      ite_done hinv43 hG with (eo_ite_true_rep _ hx_7 h_v50)
    · ite_branch hbv_7
      store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v51, s2, hinv2, h_v51⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_v4 h_v6 v4 v6
      store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v52, s3, hinv3, h_v52⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 dropping
      store_step with CtorSpec.eo_str_2ein_5fre.constant s3 hinv3 h64 as ⟨v53, s4, hinv4, h_v53⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 dropping hinv3 s3
      store_step with CtorSpec.eo_str_2esubstr.constant s4 hinv4 h64 as ⟨v54, s5, hinv5, h_v54⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 h_v53 dropping hinv4 s4
      store_step with Store.apply_rep s5 v54 a0 _ _ hinv5 h64 h_v54 h_a0 (by ns_tac) (by ns_tac) as ⟨v55, s6, hinv6, h_v55⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 h_v53 dropping h_v54 hinv5 s5 v54
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by scalar_tac) hinv6 h64 as ⟨v56, s7, hinv7, h_v56⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 h_v53 h_v55 dropping hinv6 s6
      store_step with Store.apply_rep s7 v55 v56 _ _ hinv7 h64 h_v55 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s8, hinv8, h_v57⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 h_v53 dropping h_v55 h_v56 hinv7 s7 v55 v56
      store_step with ih.eo__24str_5ffixed_5flen_5fre s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v58, s9, hinv9, h_v58⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 h_v53 h_v57 dropping hinv8 s8
      store_step with Store.apply_mk_rep s9 v57 v58 _ _ hinv9 h64 h_v57 h_v58 as ⟨v59, s10, hinv10, h_v59⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 h_v53 dropping h_v57 h_v58 hinv9 s9 v57 v58
      store_step with Store.apply_mk_rep s10 v53 v59 _ _ hinv10 h64 h_v53 h_v59 as ⟨v60, s11, hinv11, h_v60⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 dropping h_v53 h_v59 hinv10 s10 v53 v59
      store_step with Store.apply_mk_rep s11 v60 v5 _ _ hinv11 h64 h_v60 h_v5 as ⟨v61, s12, hinv12, h_v61⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 h_v52 dropping h_v60 hinv11 s11 v60
      store_step with Store.apply_mk_rep s12 v52 v61 _ _ hinv12 h64 h_v52 h_v61 as ⟨v62, s13, hinv13, h_v62⟩ growing hG carrying h_a0 h_v2 h_v5 h_v51 dropping h_v52 h_v61 hinv12 s12 v52 v61
      store_step with Store.apply_mk_rep s13 v51 v62 _ _ hinv13 h64 h_v51 h_v62 as ⟨v63, s14, hinv14, h_v63⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v51 h_v62 hinv13 s13 v51 v62
      store_step with CtorSpec.eo_or.constant s14 hinv14 h64 as ⟨v64, s15, hinv15, h_v64⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 dropping hinv14 s14
      store_step with CtorSpec.eo_not.constant s15 hinv15 h64 as ⟨v65, s16, hinv16, h_v65⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 dropping hinv15 s15
      store_step with CtorSpec.eo_str_2ein_5fre.constant s16 hinv16 h64 as ⟨v66, s17, hinv17, h_v66⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 dropping hinv16 s16
      store_step with CtorSpec.eo_str_2esubstr.constant s17 hinv17 h64 as ⟨v67, s18, hinv18, h_v67⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 dropping hinv17 s17
      store_step with Store.apply_rep s18 v67 a0 _ _ hinv18 h64 h_v67 h_a0 (by ns_tac) (by ns_tac) as ⟨v68, s19, hinv19, h_v68⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 dropping h_v67 hinv18 s18 v67
      store_step with ih.eo__24str_5ffixed_5flen_5fre s19 v5 _ hinv19 h64 (hG.rem hrem) h_v5 as ⟨v69, s20, hinv20, h_v69⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 h_v68 dropping hinv19 s19
      store_step with Store.apply_mk_rep s20 v68 v69 _ _ hinv20 h64 h_v68 h_v69 as ⟨v70, s21, hinv21, h_v70⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 dropping h_v68 h_v69 hinv20 s20 v68 v69
      store_step with CtorSpec.eo__2d.constant s21 hinv21 h64 as ⟨v71, s22, hinv22, h_v71⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 h_v70 dropping hinv21 s21
      store_step with CtorSpec.eo_str_2elen.constant s22 hinv22 h64 as ⟨v72, s23, hinv23, h_v72⟩ growing hG carrying h_a0 h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 h_v70 h_v71 dropping hinv22 s22
      store_step with Store.apply_rep s23 v72 a0 _ _ hinv23 h64 h_v72 h_a0 (by ns_tac) (by ns_tac) as ⟨v73, s24, hinv24, h_v73⟩ growing hG carrying h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 h_v70 h_v71 dropping h_a0 h_v72 hinv23 s23 v72
      store_step with Store.apply_rep s24 v71 v73 _ _ hinv24 h64 h_v71 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s25, hinv25, h_v74⟩ growing hG carrying h_v2 h_v5 h_v63 h_v64 h_v65 h_v66 h_v70 dropping h_v71 h_v73 hinv24 s24 v71 v73
      store_step with ih.eo__24str_5ffixed_5flen_5fre s25 v5 _ hinv25 h64 (hG.rem hrem) h_v5 as ⟨v75, s26, hinv26, h_v75⟩ growing hG carrying h_v2 h_v63 h_v64 h_v65 h_v66 h_v70 h_v74 dropping h_v5 hinv25 s25 v5
      store_step with Store.apply_mk_rep s26 v74 v75 _ _ hinv26 h64 h_v74 h_v75 as ⟨v76, s27, hinv27, h_v76⟩ growing hG carrying h_v2 h_v63 h_v64 h_v65 h_v66 h_v70 dropping h_v74 h_v75 hinv26 s26 v74 v75
      store_step with Store.apply_mk_rep s27 v70 v76 _ _ hinv27 h64 h_v70 h_v76 as ⟨v77, s28, hinv28, h_v77⟩ growing hG carrying h_v2 h_v63 h_v64 h_v65 h_v66 dropping h_v70 h_v76 hinv27 s27 v70 v76
      store_step with Store.apply_mk_rep s28 v66 v77 _ _ hinv28 h64 h_v66 h_v77 as ⟨v78, s29, hinv29, h_v78⟩ growing hG carrying h_v2 h_v63 h_v64 h_v65 dropping h_v66 h_v77 hinv28 s28 v66 v77
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s29 hinv29 h64 as ⟨v79, s30, hinv30, h_v79⟩ growing hG carrying h_v2 h_v63 h_v64 h_v65 h_v78 dropping hinv29 s29
      step as ⟨e_v80, he_v80⟩
      store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s30 e_v80 (by rw [he_v80]; rfl) h_v79 h_v2 hinv30 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v80, s31, hinv31, h_v80⟩ growing hG carrying h_v63 h_v64 h_v65 h_v78 dropping h_v2 h_v79 he_v80 hinv30 e_v80 s30 v2 v79
      store_step with Store.apply_mk_rep s31 v78 v80 _ _ hinv31 h64 h_v78 h_v80 as ⟨v81, s32, hinv32, h_v81⟩ growing hG carrying h_v63 h_v64 h_v65 dropping h_v78 h_v80 hinv31 s31 v78 v80
      store_step with Store.apply_mk_rep s32 v65 v81 _ _ hinv32 h64 h_v65 h_v81 as ⟨v82, s33, hinv33, h_v82⟩ growing hG carrying h_v63 h_v64 dropping h_v65 h_v81 hinv32 s32 v65 v81
      store_step with Store.apply_mk_rep s33 v64 v82 _ _ hinv33 h64 h_v64 h_v82 as ⟨v83, s34, hinv34, h_v83⟩ growing hG carrying h_v63 dropping h_v64 h_v82 hinv33 s33 v64 v82
      store_step with Store.literal_boolean_spec s34 false hinv34 h64 as ⟨v84, s35, hinv35, h_v84⟩ growing hG carrying h_v63 h_v83 dropping hinv34 s34
      store_step with Store.apply_mk_rep s35 v83 v84 _ _ hinv35 h64 h_v83 h_v84 as ⟨v85, s36, hinv36, h_v85⟩ growing hG carrying h_v63 dropping h_v83 h_v84 hinv35 s35 v83 v84
      store_step with Store.apply_mk_rep s36 v63 v85 _ _ hinv36 h64 h_v63 h_v85 as ⟨v86, s37, hinv37, h_v86⟩ growing hG carrying dropping h_v63 h_v85 hinv36 s36 v63 v85
      ite_done hinv37 hG with (eo_ite_false_rep _ hx_7 h_v86)
    · ite_branch hbv_7
      ite_stuck hinv1 hG with hx_7)
  store_step with h_ite_v87 as ⟨v87, s2, hinv2, h_v87⟩ growing hG carrying dropping h_ite_v87 h_v2 h_v4 h_v5 h_v6 hinv1 s1 v2 v4 v5 v6
  case_done hinv2 hG with h_v87 in EoCases.__mk_re_unfold_neg_concat_fixed.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__mk_re_unfold_neg_concat_fixed` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_re_unfold_neg_concat_fixed x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_re_unfold_neg_concat_fixed.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_re_unfold_neg_concat_fixed
  unfold EoCases.__mk_re_unfold_neg_concat_fixed.case_0
  logos_eq

theorem body_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_re_unfold_neg_concat_fixed x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__mk_re_unfold_neg_concat_fixed.case_0

theorem eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_re_unfold_neg_concat_fixed x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fre_5funfold_5fneg_5fconcat_5ffixed_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fre_5funfold_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fre_5funfold_5fpos s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_re_unfold_pos.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_re_unfold_pos.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fre_5funfold_5fpos
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_pos.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_pos.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo_re_2ediff.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 h_v4 dropping hinv2 s2
  store_step with Store.apply_rep s3 v5 v2 _ _ hinv3 h64 h_v5 h_v2 (by ns_tac) (by ns_tac) as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v5 hinv3 s3 v5
  store_step with CtorSpec.eo_str_2eto_5fre.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_v2 h_v4 h_v6 dropping hinv4 s4
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_v2 h_v4 h_v6 h_v7 dropping hinv5 s5
  store_step with Store.apply_rep s6 v7 v8 _ _ hinv6 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_v2 h_v4 h_v6 dropping h_v7 h_v8 hinv6 s6 v7 v8
  store_step with Store.apply_rep s7 v6 v9 _ _ hinv7 h64 h_v6 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v6 h_v9 hinv7 s7 v6 v9
  store_step with Store.apply_rep s8 v4 v10 _ _ hinv8 h64 h_v4 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_v2 dropping h_v10 h_v4 hinv8 s8 v10 v4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s9 hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 h_v2 h_v11 dropping hinv9 s9
  store_step with CtorSpec.eo_re_2e_2a.constant s10 hinv10 h64 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 dropping hinv10 s10
  store_step with Store.apply_rep s11 v13 v2 _ _ hinv11 h64 h_v13 h_v2 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a0 h_v2 h_v11 h_v12 dropping h_v13 hinv11 s11 v13
  store_step with Store.apply_rep s12 v12 v14 _ _ hinv12 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a0 h_v2 h_v11 dropping h_v12 h_v14 hinv12 s12 v12 v14
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s13 hinv13 h64 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 dropping hinv13 s13
  store_step with CtorSpec.eo_re_2ediff.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v16 dropping hinv14 s14
  store_step with Store.apply_rep s15 v17 v2 _ _ hinv15 h64 h_v17 h_v2 (by ns_tac) (by ns_tac) as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v16 dropping h_v17 hinv15 s15 v17
  store_step with CtorSpec.eo_str_2eto_5fre.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v16 h_v18 dropping hinv16 s16
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v16 h_v18 h_v19 dropping hinv17 s17
  store_step with Store.apply_rep s18 v19 v20 _ _ hinv18 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v16 h_v18 dropping h_v19 h_v20 hinv18 s18 v19 v20
  store_step with Store.apply_rep s19 v18 v21 _ _ hinv19 h64 h_v18 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v16 dropping h_v18 h_v21 hinv19 s19 v18 v21
  store_step with Store.apply_rep s20 v16 v22 _ _ hinv20 h64 h_v16 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 dropping h_v16 h_v22 hinv20 s20 v16 v22
  store_step with CtorSpec.eo_str_2eto_5fre.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v23 dropping hinv21 s21
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s22 _ _ rfl hinv22 h64 as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v23 h_v24 dropping hinv22 s22
  store_step with Store.apply_rep s23 v24 v25 _ _ hinv23 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 h_v23 dropping h_v24 h_v25 hinv23 s23 v24 v25
  store_step with Store.apply_rep s24 v23 v26 _ _ hinv24 h64 h_v23 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_a0 h_v2 h_v11 h_v15 dropping h_v23 h_v26 hinv24 s24 v23 v26
  store_step with Store.apply_rep s25 v15 v27 _ _ hinv25 h64 h_v15 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_a0 h_v2 h_v11 dropping h_v15 h_v27 hinv25 s25 v15 v27
  store_step with Store.apply_rep s26 v11 v28 _ _ hinv26 h64 h_v11 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_a0 h_v2 dropping h_v11 h_v28 hinv26 s26 v11 v28
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s27 hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_a0 h_v2 h_v29 dropping hinv27 s27
  store_step with CtorSpec.eo_re_2ediff.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_a0 h_v2 h_v29 h_v30 dropping hinv28 s28
  store_step with Store.apply_rep s29 v31 v2 _ _ hinv29 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_a0 h_v2 h_v29 h_v30 dropping h_v31 hinv29 s29 v31
  store_step with CtorSpec.eo_str_2eto_5fre.constant s30 hinv30 h64 as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_a0 h_v2 h_v29 h_v30 h_v32 dropping hinv30 s30
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s31 _ _ rfl hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_a0 h_v2 h_v29 h_v30 h_v32 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_a0 h_v2 h_v29 h_v30 h_v32 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v32 v35 _ _ hinv33 h64 h_v32 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_a0 h_v2 h_v29 h_v30 dropping h_v32 h_v35 hinv33 s33 v32 v35
  store_step with Store.apply_rep s34 v30 v36 _ _ hinv34 h64 h_v30 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_a0 h_v2 h_v29 dropping h_v30 h_v36 hinv34 s34 v30 v36
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_re_2e_2a.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v38 dropping hinv36 s36
  store_step with Store.apply_rep s37 v39 v2 _ _ hinv37 h64 h_v39 h_v2 (by ns_tac) (by ns_tac) as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v38 dropping h_v39 hinv37 s37 v39
  store_step with Store.apply_rep s38 v38 v40 _ _ hinv38 h64 h_v38 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 dropping h_v38 h_v40 hinv38 s38 v38 v40
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 dropping hinv39 s39
  store_step with CtorSpec.eo_re_2ediff.constant s40 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v42 dropping hinv40 s40
  store_step with Store.apply_rep s41 v43 v2 _ _ hinv41 h64 h_v43 h_v2 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v42 dropping h_v43 hinv41 s41 v43
  store_step with CtorSpec.eo_str_2eto_5fre.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v42 h_v44 dropping hinv42 s42
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s43 _ _ rfl hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v42 h_v44 h_v45 dropping hinv43 s43
  store_step with Store.apply_rep s44 v45 v46 _ _ hinv44 h64 h_v45 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v42 h_v44 dropping h_v45 h_v46 hinv44 s44 v45 v46
  store_step with Store.apply_rep s45 v44 v47 _ _ hinv45 h64 h_v44 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v42 dropping h_v44 h_v47 hinv45 s45 v44 v47
  store_step with Store.apply_rep s46 v42 v48 _ _ hinv46 h64 h_v42 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 dropping h_v42 h_v48 hinv46 s46 v42 v48
  store_step with CtorSpec.eo_str_2eto_5fre.constant s47 hinv47 h64 as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v49 dropping hinv47 s47
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s48 _ _ rfl hinv48 h64 as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v49 h_v50 dropping hinv48 s48
  store_step with Store.apply_rep s49 v50 v51 _ _ hinv49 h64 h_v50 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 h_v49 dropping h_v50 h_v51 hinv49 s49 v50 v51
  store_step with Store.apply_rep s50 v49 v52 _ _ hinv50 h64 h_v49 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 h_v41 dropping h_v49 h_v52 hinv50 s50 v49 v52
  store_step with Store.apply_rep s51 v41 v53 _ _ hinv51 h64 h_v41 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_a0 h_v2 h_v29 h_v37 dropping h_v41 h_v53 hinv51 s51 v41 v53
  store_step with Store.apply_rep s52 v37 v54 _ _ hinv52 h64 h_v37 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_a0 h_v2 h_v29 dropping h_v37 h_v54 hinv52 s52 v37 v54
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s53 0#u32 (0) (by scalar_tac) hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_a0 h_v2 h_v29 h_v55 dropping hinv53 s53
  store_step with ih.eo__24re_5funfold_5fpos_5fconcat_5frec s54 a0 v29 v55 v56 _ _ _ _ hinv54 h64 (hG.rem hrem) h_a0 h_v29 h_v55 h_v56 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_a0 h_v2 dropping h_v29 h_v55 h_v56 hinv54 s54 v29 v55 v56
  store_step with ih.eo__24mk_5fre_5funfold_5fpos_5fstar s55 a0 v2 v57 _ _ _ hinv55 h64 (hG.rem hrem) h_a0 h_v2 h_v57 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying dropping h_a0 h_v2 h_v57 hinv55 s55 v2 v57
  case_done hinv56 hG with h_v58 in EoCases.__mk_re_unfold_pos.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

theorem case_1_eo__24mk_5fre_5funfold_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fre_5funfold_5fpos s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_re_unfold_pos.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_re_unfold_pos.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fre_5funfold_5fpos
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_pos.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_pos.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_pos.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v8 hinv3 s3 v8
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 dropping h_v10 hinv5 s5 v10
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 dropping h_v11 hinv6 s6 v11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v12 dropping hinv7 s7
  store_step with ih.eo__24re_5funfold_5fpos_5fconcat_5frec s8 a0 v9 v12 v13 _ _ _ _ hinv8 h64 (hG.rem hrem) h_a0 h_v9 h_v12 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v12 h_v13 h_v9 hinv8 s8 v12 v13 v9
  store_step with ih.eo__24pair_5fsecond s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v14 hinv9 s9 v14
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 dropping hinv10 s10
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_eq s11 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v15 h_v16 he_v17 hinv11 e_v17 s11 v15 v16
  have h_ite_v54 := (show if_5_eo__24mk_5fre_5funfold_5fpos s12 v17 a0 v5 v2 ⦃ r s' => s'.Inv ∧ s12.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_5_eo__24mk_5fre_5funfold_5fpos
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s12
    rcases Store.boolean_value_term h_v17 with ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩
    · ite_branch hbv_18
      store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v17 v17
      store_step with Store.apply_rep s13 v18 a0 _ _ hinv13 h64 h_v18 h_a0 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v18 v18
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s14 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 dropping
      store_step with Store.apply_rep s15 v20 v5 _ _ hinv15 h64 h_v20 h_v5 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 dropping h_v20 v20
      store_step with Store.apply_rep s16 v21 v2 _ _ hinv16 h64 h_v21 h_v2 (by ns_tac) (by ns_tac) as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 dropping h_v21 v21
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s17 hinv17 h64 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 h_v22 dropping
      store_step with Store.apply_rep s18 v23 v5 _ _ hinv18 h64 h_v23 h_v5 (by ns_tac) (by ns_tac) as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 h_v22 dropping h_v23 v23
      store_step with Store.apply_rep s19 v24 v2 _ _ hinv19 h64 h_v24 h_v2 (by ns_tac) (by ns_tac) as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 h_v22 dropping h_v24 v24
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s20 0#u32 (0) (by scalar_tac) hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 h_v22 h_v25 dropping
      store_step with ih.eo__24re_5funfold_5fpos_5fconcat_5frec s21 a0 v22 v25 v26 _ _ _ _ hinv21 h64 (hG.rem hrem) h_a0 h_v22 h_v25 h_v26 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 dropping h_v22 h_v25 h_v26 v22 v25 v26
      store_step with ih.eo__24pair_5ffirst s22 v27 _ hinv22 h64 (hG.rem hrem) h_v27 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v19 dropping h_v27 v27
      store_step with Store.apply_mk_rep s23 v19 v28 _ _ hinv23 h64 h_v19 h_v28 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v19 h_v28 v19 v28
      ite_done hinv24 hG with (eo_ite_true_rep _ hx_18 h_v29)
    · ite_branch hbv_18
      store_step with CtorSpec.eo_and.constant s12 hinv12 h64 as ⟨v30, s13, hinv13, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v17 v17
      store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v31, s14, hinv14, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 dropping
      store_step with Store.apply_rep s14 v31 a0 _ _ hinv14 h64 h_v31 h_a0 (by ns_tac) (by ns_tac) as ⟨v32, s15, hinv15, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 dropping h_v31 hinv14 s14 v31
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s15 hinv15 h64 as ⟨v33, s16, hinv16, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 dropping hinv15 s15
      store_step with Store.apply_rep s16 v33 v5 _ _ hinv16 h64 h_v33 h_v5 (by ns_tac) (by ns_tac) as ⟨v34, s17, hinv17, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 dropping h_v33 hinv16 s16 v33
      store_step with Store.apply_rep s17 v34 v2 _ _ hinv17 h64 h_v34 h_v2 (by ns_tac) (by ns_tac) as ⟨v35, s18, hinv18, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 dropping h_v34 hinv17 s17 v34
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s18 hinv18 h64 as ⟨v36, s19, hinv19, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 h_v35 dropping hinv18 s18
      store_step with Store.apply_rep s19 v36 v5 _ _ hinv19 h64 h_v36 h_v5 (by ns_tac) (by ns_tac) as ⟨v37, s20, hinv20, h_v37⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 h_v35 dropping h_v36 hinv19 s19 v36
      store_step with Store.apply_rep s20 v37 v2 _ _ hinv20 h64 h_v37 h_v2 (by ns_tac) (by ns_tac) as ⟨v38, s21, hinv21, h_v38⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 h_v35 dropping h_v37 hinv20 s20 v37
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s21 0#u32 (0) (by scalar_tac) hinv21 h64 as ⟨v39, s22, hinv22, h_v39⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 h_v35 h_v38 dropping hinv21 s21
      store_step with ih.eo__24re_5funfold_5fpos_5fconcat_5frec s22 a0 v35 v38 v39 _ _ _ _ hinv22 h64 (hG.rem hrem) h_a0 h_v35 h_v38 h_v39 as ⟨v40, s23, hinv23, h_v40⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 dropping h_v35 h_v38 h_v39 hinv22 s22 v35 v38 v39
      store_step with ih.eo__24pair_5ffirst s23 v40 _ hinv23 h64 (hG.rem hrem) h_v40 as ⟨v41, s24, hinv24, h_v41⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 h_v32 dropping h_v40 hinv23 s23 v40
      store_step with Store.apply_mk_rep s24 v32 v41 _ _ hinv24 h64 h_v32 h_v41 as ⟨v42, s25, hinv25, h_v42⟩ growing hG carrying h_a0 h_v2 h_v5 h_v30 dropping h_v32 h_v41 hinv24 s24 v32 v41
      store_step with Store.apply_mk_rep s25 v30 v42 _ _ hinv25 h64 h_v30 h_v42 as ⟨v43, s26, hinv26, h_v43⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v30 h_v42 hinv25 s25 v30 v42
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s26 hinv26 h64 as ⟨v44, s27, hinv27, h_v44⟩ growing hG carrying h_a0 h_v2 h_v5 h_v43 dropping hinv26 s26
      store_step with Store.apply_rep s27 v44 v5 _ _ hinv27 h64 h_v44 h_v5 (by ns_tac) (by ns_tac) as ⟨v45, s28, hinv28, h_v45⟩ growing hG carrying h_a0 h_v2 h_v5 h_v43 dropping h_v44 hinv27 s27 v44
      store_step with Store.apply_rep s28 v45 v2 _ _ hinv28 h64 h_v45 h_v2 (by ns_tac) (by ns_tac) as ⟨v46, s29, hinv29, h_v46⟩ growing hG carrying h_a0 h_v2 h_v5 h_v43 dropping h_v45 hinv28 s28 v45
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s29 hinv29 h64 as ⟨v47, s30, hinv30, h_v47⟩ growing hG carrying h_a0 h_v2 h_v5 h_v43 h_v46 dropping hinv29 s29
      store_step with Store.apply_rep s30 v47 v5 _ _ hinv30 h64 h_v47 h_v5 (by ns_tac) (by ns_tac) as ⟨v48, s31, hinv31, h_v48⟩ growing hG carrying h_a0 h_v2 h_v43 h_v46 dropping h_v47 h_v5 hinv30 s30 v47 v5
      store_step with Store.apply_rep s31 v48 v2 _ _ hinv31 h64 h_v48 h_v2 (by ns_tac) (by ns_tac) as ⟨v49, s32, hinv32, h_v49⟩ growing hG carrying h_a0 h_v43 h_v46 dropping h_v2 h_v48 hinv31 s31 v2 v48
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by scalar_tac) hinv32 h64 as ⟨v50, s33, hinv33, h_v50⟩ growing hG carrying h_a0 h_v43 h_v46 h_v49 dropping hinv32 s32
      store_step with ih.eo__24re_5funfold_5fpos_5fconcat_5frec s33 a0 v46 v49 v50 _ _ _ _ hinv33 h64 (hG.rem hrem) h_a0 h_v46 h_v49 h_v50 as ⟨v51, s34, hinv34, h_v51⟩ growing hG carrying h_v43 dropping h_a0 h_v46 h_v49 h_v50 hinv33 s33 v46 v49 v50
      store_step with ih.eo__24pair_5fsecond s34 v51 _ hinv34 h64 (hG.rem hrem) h_v51 as ⟨v52, s35, hinv35, h_v52⟩ growing hG carrying h_v43 dropping h_v51 hinv34 s34 v51
      store_step with Store.apply_mk_rep s35 v43 v52 _ _ hinv35 h64 h_v43 h_v52 as ⟨v53, s36, hinv36, h_v53⟩ growing hG carrying dropping h_v43 h_v52 hinv35 s35 v43 v52
      ite_done hinv36 hG with (eo_ite_false_rep _ hx_18 h_v53)
    · ite_branch hbv_18
      ite_stuck hinv12 hG with hx_18)
  store_step with h_ite_v54 as ⟨v54, s13, hinv13, h_v54⟩ growing hG carrying dropping h_a0 h_ite_v54 h_v17 h_v2 h_v5 hinv12 s12 v17 v2 v5
  case_done hinv13 hG with h_v54 in EoCases.__mk_re_unfold_pos.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__mk_re_unfold_pos` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fre_5funfold_5fpos.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mk_re_unfold_pos x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_re_unfold_pos.case_0 x_a0 x_a1, EoCases.__mk_re_unfold_pos.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mk_re_unfold_pos
  unfold EoCases.__mk_re_unfold_pos.case_0 EoCases.__mk_re_unfold_pos.case_1
  logos_eq

theorem body_eo__24mk_5fre_5funfold_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mk_5fre_5funfold_5fpos s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_re_unfold_pos x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fre_5funfold_5fpos.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mk_5fre_5funfold_5fpos
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24mk_5fre_5funfold_5fpos_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24mk_5fre_5funfold_5fpos_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__mk_re_unfold_pos.case_0 EoCases.__mk_re_unfold_pos.case_1

theorem eo__24mk_5fre_5funfold_5fpos_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fre_5funfold_5fpos.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mk_5fre_5funfold_5fpos
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fre_5funfold_5fpos s1 a0 a1) (fun s' t => Represents.rep s' t (__mk_re_unfold_pos x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fre_5funfold_5fpos_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fre_5funfold_5fpos_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fre_5funfold_5fpos_5fstar s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_re_unfold_pos_star.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_re_unfold_pos_star.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fre_5funfold_5fpos_5fstar
  have hG := Store.Grows.refl s
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_re_unfold_pos_star.case_0
  store_step with CtorSpec.eo__40_40pair.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 h_v4 h_v5 dropping h_a2 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mk_re_unfold_pos_star.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a1 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v9 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__mk_re_unfold_pos_star.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v16 h_v18 h_v19 dropping h_v11 h_v13 h_v15 h_v9 hinv2 s2 v11 v13 v15 v9
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v16 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__mk_re_unfold_pos_star.case_0
  pat_unapply h_v22 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__mk_re_unfold_pos_star.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v23 h_v25 h_v26 dropping h_v16 h_v18 h_v20 h_v22 hinv3 s3 v16 v18 v20 v22
  pat_same v25 v27 with h_v25 h_v27 using hinv4 else hinv4 hG in EoCases.__mk_re_unfold_pos_star.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s4 _ _ rfl hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v23 h_v26 dropping h_v25 h_v27 hinv4 s4 v25 v27
  pat_same v23 v28 with h_v23 h_v28 using hinv5 else hinv5 hG in EoCases.__mk_re_unfold_pos_star.case_0
  store_step with CtorSpec.eo_or.constant s5 hinv5 h64 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 dropping h_v23 h_v28 hinv5 s5 v23 v28
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v29 dropping hinv6 s6
  store_step with Store.apply_rep s7 v30 a0 _ _ hinv7 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v29 dropping h_v30 hinv7 s7 v30
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v29 h_v31 dropping hinv8 s8
  store_step with Store.apply_rep s9 v31 v32 _ _ hinv9 h64 h_v31 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v29 dropping h_v31 h_v32 hinv9 s9 v31 v32
  store_step with Store.apply_rep s10 v29 v33 _ _ hinv10 h64 h_v29 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s11, hinv11, h_v34⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 dropping h_v29 h_v33 hinv10 s10 v29 v33
  store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v35, s12, hinv12, h_v35⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v34 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2ein_5fre.constant s12 hinv12 h64 as ⟨v36, s13, hinv13, h_v36⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v34 h_v35 dropping hinv12 s12
  store_step with Store.apply_rep s13 v36 a0 _ _ hinv13 h64 h_v36 h_a0 (by ns_tac) (by ns_tac) as ⟨v37, s14, hinv14, h_v37⟩ growing hG carrying h_a0 h_a1 h_v2 h_v12 h_v19 h_v26 h_v34 h_v35 dropping h_v36 hinv13 s13 v36
  store_step with Store.apply_rep s14 v37 a1 _ _ hinv14 h64 h_v37 h_a1 (by ns_tac) (by ns_tac) as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_a0 h_v2 h_v12 h_v19 h_v26 h_v34 h_v35 dropping h_a1 h_v37 hinv14 s14 v37
  store_step with Store.apply_rep s15 v35 v38 _ _ hinv15 h64 h_v35 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s16, hinv16, h_v39⟩ growing hG carrying h_a0 h_v2 h_v12 h_v19 h_v26 h_v34 dropping h_v35 h_v38 hinv15 s15 v35 v38
  store_step with CtorSpec.eo_or.constant s16 hinv16 h64 as ⟨v40, s17, hinv17, h_v40⟩ growing hG carrying h_a0 h_v2 h_v12 h_v19 h_v26 h_v34 h_v39 dropping hinv16 s16
  store_step with CtorSpec.eo_and.constant s17 hinv17 h64 as ⟨v41, s18, hinv18, h_v41⟩ growing hG carrying h_a0 h_v2 h_v12 h_v19 h_v26 h_v34 h_v39 h_v40 dropping hinv17 s17
  store_step with CtorSpec.eo__3d.constant s18 hinv18 h64 as ⟨v42, s19, hinv19, h_v42⟩ growing hG carrying h_a0 h_v2 h_v12 h_v19 h_v26 h_v34 h_v39 h_v40 h_v41 dropping hinv18 s18
  store_step with Store.apply_rep s19 v42 a0 _ _ hinv19 h64 h_v42 h_a0 (by ns_tac) (by ns_tac) as ⟨v43, s20, hinv20, h_v43⟩ growing hG carrying h_v2 h_v12 h_v19 h_v26 h_v34 h_v39 h_v40 h_v41 dropping h_a0 h_v42 hinv19 s19 v42
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s20 hinv20 h64 as ⟨v44, s21, hinv21, h_v44⟩ growing hG carrying h_v2 h_v12 h_v19 h_v26 h_v34 h_v39 h_v40 h_v41 h_v43 dropping hinv20 s20
  store_step with Store.apply_rep s21 v44 v12 _ _ hinv21 h64 h_v44 h_v12 (by ns_tac) (by ns_tac) as ⟨v45, s22, hinv22, h_v45⟩ growing hG carrying h_v2 h_v19 h_v26 h_v34 h_v39 h_v40 h_v41 h_v43 dropping h_v12 h_v44 hinv21 s21 v12 v44
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v46, s23, hinv23, h_v46⟩ growing hG carrying h_v2 h_v19 h_v26 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 dropping hinv22 s22
  store_step with Store.apply_rep s23 v46 v19 _ _ hinv23 h64 h_v46 h_v19 (by ns_tac) (by ns_tac) as ⟨v47, s24, hinv24, h_v47⟩ growing hG carrying h_v2 h_v26 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 dropping h_v19 h_v46 hinv23 s23 v19 v46
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v48, s25, hinv25, h_v48⟩ growing hG carrying h_v2 h_v26 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 h_v47 dropping hinv24 s24
  store_step with Store.apply_rep s25 v48 v26 _ _ hinv25 h64 h_v48 h_v26 (by ns_tac) (by ns_tac) as ⟨v49, s26, hinv26, h_v49⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 h_v47 dropping h_v26 h_v48 hinv25 s25 v26 v48
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s26 _ _ rfl hinv26 h64 as ⟨v50, s27, hinv27, h_v50⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 h_v47 h_v49 dropping hinv26 s26
  store_step with Store.apply_rep s27 v49 v50 _ _ hinv27 h64 h_v49 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s28, hinv28, h_v51⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 h_v47 dropping h_v49 h_v50 hinv27 s27 v49 v50
  store_step with Store.apply_rep s28 v47 v51 _ _ hinv28 h64 h_v47 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s29, hinv29, h_v52⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 h_v41 h_v43 h_v45 dropping h_v47 h_v51 hinv28 s28 v47 v51
  store_step with Store.apply_rep s29 v45 v52 _ _ hinv29 h64 h_v45 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s30, hinv30, h_v53⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 h_v41 h_v43 dropping h_v45 h_v52 hinv29 s29 v45 v52
  store_step with Store.apply_rep s30 v43 v53 _ _ hinv30 h64 h_v43 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s31, hinv31, h_v54⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 h_v41 dropping h_v43 h_v53 hinv30 s30 v43 v53
  store_step with Store.apply_rep s31 v41 v54 _ _ hinv31 h64 h_v41 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s32, hinv32, h_v55⟩ growing hG carrying h_v2 h_v34 h_v39 h_v40 dropping h_v41 h_v54 hinv31 s31 v41 v54
  store_step with Store.apply_rep s32 v55 v2 _ _ hinv32 h64 h_v55 h_v2 (by ns_tac) (by ns_tac) as ⟨v56, s33, hinv33, h_v56⟩ growing hG carrying h_v34 h_v39 h_v40 dropping h_v2 h_v55 hinv32 s32 v2 v55
  store_step with Store.apply_rep s33 v40 v56 _ _ hinv33 h64 h_v40 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s34, hinv34, h_v57⟩ growing hG carrying h_v34 h_v39 dropping h_v40 h_v56 hinv33 s33 v40 v56
  store_step with Store.literal_boolean_spec s34 false hinv34 h64 as ⟨v58, s35, hinv35, h_v58⟩ growing hG carrying h_v34 h_v39 h_v57 dropping hinv34 s34
  store_step with Store.apply_rep s35 v57 v58 _ _ hinv35 h64 h_v57 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s36, hinv36, h_v59⟩ growing hG carrying h_v34 h_v39 dropping h_v57 h_v58 hinv35 s35 v57 v58
  store_step with Store.apply_rep s36 v39 v59 _ _ hinv36 h64 h_v39 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s37, hinv37, h_v60⟩ growing hG carrying h_v34 dropping h_v39 h_v59 hinv36 s36 v39 v59
  store_step with Store.apply_rep s37 v34 v60 _ _ hinv37 h64 h_v34 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s38, hinv38, h_v61⟩ growing hG carrying dropping h_v34 h_v60 hinv37 s37 v34 v60
  case_done hinv38 hG with h_v61 in EoCases.__mk_re_unfold_pos_star.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23 hn_v25 hn_v26

/-- logos's `__mk_re_unfold_pos_star` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fre_5funfold_5fpos_5fstar.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_re_unfold_pos_star x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_re_unfold_pos_star.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_re_unfold_pos_star
  unfold EoCases.__mk_re_unfold_pos_star.case_0
  logos_eq

theorem body_eo__24mk_5fre_5funfold_5fpos_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fre_5funfold_5fpos_5fstar s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_re_unfold_pos_star x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fre_5funfold_5fpos_5fstar.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fre_5funfold_5fpos_5fstar
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fre_5funfold_5fpos_5fstar_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__mk_re_unfold_pos_star.case_0

theorem eo__24mk_5fre_5funfold_5fpos_5fstar_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fre_5funfold_5fpos_5fstar.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fre_5funfold_5fpos_5fstar
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24mk_5fre_5funfold_5fpos_5fstar s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_re_unfold_pos_star x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fre_5funfold_5fpos_5fstar_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24mk_5fskolems_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24mk_5fskolems s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_skolems.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_skolems.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mk_5fskolems
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mk_skolems.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mk_skolems.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mk_skolems.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__40quantifiers_5fskolemize.construct s2 e_v8 (by rw [he_v8]; rfl) h_a1 h_a2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v9 dropping hinv4 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_add s5 e_v11 (by rw [he_v11]; rfl) h_a2 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_v2 h_v9 dropping h_a2 h_v10 he_v11 hinv5 e_v11 s5 v10
  store_step with ih.eo__24mk_5fskolems s6 v2 a1 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v2 h_a1 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_a1 h_v11 h_v2 hinv6 s6 v11 v2
  store_step with Store.apply_mk_rep s7 v9 v12 _ _ hinv7 h64 h_v9 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 h_v9 hinv7 s7 v12 v9
  case_done hinv8 hG with h_v13 in EoCases.__mk_skolems.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24mk_5fskolems_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24mk_5fskolems s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mk_skolems.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mk_skolems.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mk_5fskolems
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mk_skolems.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__mk_skolems.case_1 using hn_a0 hn_a1 hn_a2

/-- logos's `__mk_skolems` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mk_5fskolems.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __mk_skolems x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mk_skolems.case_0 x_a0 x_a1 x_a2, EoCases.__mk_skolems.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __mk_skolems
  unfold EoCases.__mk_skolems.case_0 EoCases.__mk_skolems.case_1
  logos_eq

theorem body_eo__24mk_5fskolems_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24mk_5fskolems s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mk_skolems x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mk_5fskolems.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24mk_5fskolems
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24mk_5fskolems_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24mk_5fskolems_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__mk_skolems.case_0 EoCases.__mk_skolems.case_1

theorem eo__24mk_5fskolems_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mk_5fskolems.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24mk_5fskolems
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 975#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24mk_5fskolems s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__mk_skolems x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_975 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_975 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mk_5fskolems_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
