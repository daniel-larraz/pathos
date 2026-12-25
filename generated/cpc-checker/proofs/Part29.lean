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

set_option maxHeartbeats 4380000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_87 (n : Nat) (ih : Specs n) (s130 : Store) (a0 v4 v429 v428 v427 v7 v426 v414 v413 v409 v405 v404 v403 v248 : Term) {x_a0 x_v4 x_v7 x_v426 x_v413 x_v409 x_v403 x_v248 : Eo.Term}
    (hinv130 : s130.Inv) (h64 : Platform64) (hrem : s130.remaining ≤ n) (h_a0 : Represents.rep s130 a0 x_a0) (h_v4 : Represents.rep s130 v4 x_v4) (h_v429 : Represents.rep s130 v429 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v428 : Represents.rep s130 v428 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v427 : Represents.rep s130 v427 (Eo.Term.UOp Eo.UserOp.neg)) (h_v7 : Represents.rep s130 v7 x_v7) (h_v426 : Represents.rep s130 v426 x_v426) (h_v414 : Represents.rep s130 v414 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v413 : Represents.rep s130 v413 x_v413) (h_v409 : Represents.rep s130 v409 x_v409) (h_v405 : Represents.rep s130 v405 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v404 : Represents.rep s130 v404 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v403 : Represents.rep s130 v403 x_v403) (h_v248 : Represents.rep s130 v248 x_v248) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v413 : x_v413 ≠ Eo.Term.Stuck) (hn_v409 : x_v409 ≠ Eo.Term.Stuck) :
    more_87_eo__24eo_5fprog_5fconcat_5fcprop s130 a0 v4 v429 v428 v427 v7 v426 v414 v413 v409 v405 v404 v403 v248 ⦃ r s' => s'.Inv ∧ s130.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v248 (Eo.__eo_mk_apply x_v403 (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply x_v409 (Eo.__eo_mk_apply x_v413 (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply x_v426 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_87_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s130
  have h_ite_v436 := (show if_33_eo__24eo_5fprog_5fconcat_5fcprop s130 a0 v4 ⦃ r s' => s'.Inv ∧ s130.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_33_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s130
    rcases Store.boolean_value_term h_a0 with ⟨hx_430, hbv_430⟩ | ⟨hx_430, hbv_430⟩ | ⟨hx_430, hbv_430⟩
    · ite_branch hbv_430
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s130 hinv130 h64 as ⟨v430, s131, hinv131, h_v430⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s131 hinv131 h64 as ⟨v431, s132, hinv132, h_v431⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 h_v430 dropping
      step as ⟨e_v432, he_v432⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s132 e_v432 (by rw [he_v432]; rfl) h_v431 h_v4 hinv132 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v432, s133, hinv133, h_v432⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 h_v430 dropping h_v431 he_v432 e_v432 v431
      step as ⟨e_v433, he_v433⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s133 e_v433 (by rw [he_v433]; rfl) h_v430 h_v432 hinv133 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v433, s134, hinv134, h_v433⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 dropping h_v430 h_v432 he_v433 e_v433 v430 v432
      ite_done hinv134 hG with (eo_ite_true_rep _ hx_430 h_v433)
    · ite_branch hbv_430
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s130 hinv130 h64 as ⟨v434, s131, hinv131, h_v434⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 dropping
      step as ⟨e_v435, he_v435⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s131 e_v435 (by rw [he_v435]; rfl) h_v434 h_v4 hinv131 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v435, s132, hinv132, h_v435⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 dropping h_v434 he_v435 e_v435 v434
      ite_done hinv132 hG with (eo_ite_false_rep _ hx_430 h_v435)
    · ite_branch hbv_430
      ite_stuck hinv130 hG with hx_430)
  store_step with h_ite_v436 as ⟨v436, s131, hinv131, h_v436⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 dropping h_ite_v436 s130
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s131 0#u32 (0) (by rfl) hinv131 h64 as ⟨v437, s132, hinv132, h_v437⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 h_v429 h_v436 dropping hinv131 s131
  step as ⟨e_v438, he_v438⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s132 e_v438 (by rw [he_v438]; rfl) h_v429 h_v436 h_v437 hinv132 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v438, s133, hinv133, h_v438⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 dropping h_v429 h_v436 h_v437 he_v438 hinv132 e_v438 s132 v436 v437
  store_step with Store.apply_mk_rep s133 v428 v438 _ _ hinv133 h64 h_v428 h_v438 as ⟨v439, s134, hinv134, h_v439⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 dropping h_v428 h_v438 hinv133 s133 v428 v438
  store_step with Store.apply_mk_rep s134 v427 v439 _ _ hinv134 h64 h_v427 h_v439 as ⟨v440, s135, hinv135, h_v440⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 dropping h_v427 h_v439 hinv134 s134 v427 v439
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s135 1#u32 (1) (by rfl) hinv135 h64 as ⟨v441, s136, hinv136, h_v441⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 dropping hinv135 s135
  have h_ite_v470 := (show if_36_eo__24eo_5fprog_5fconcat_5fcprop s136 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s136.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_36_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s136
    rcases Store.boolean_value_term h_a0 with ⟨hx_442, hbv_442⟩ | ⟨hx_442, hbv_442⟩ | ⟨hx_442, hbv_442⟩
    · ite_branch hbv_442
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s136 hinv136 h64 as ⟨v442, s137, hinv137, h_v442⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s137 hinv137 h64 as ⟨v443, s138, hinv138, h_v443⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v444, s139, hinv139, h_v444⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 dropping
      have h_ite_v451 := (show if_34_eo__24eo_5fprog_5fconcat_5fcprop s139 a0 v4 ⦃ r s' => s'.Inv ∧ s139.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_34_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s139
        rcases Store.boolean_value_term h_a0 with ⟨hx_445, hbv_445⟩ | ⟨hx_445, hbv_445⟩ | ⟨hx_445, hbv_445⟩
        · ite_branch hbv_445
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v445, s140, hinv140, h_v445⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v446, s141, hinv141, h_v446⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 h_v445 dropping
          step as ⟨e_v447, he_v447⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v447 (by rw [he_v447]; rfl) h_v446 h_v4 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v447, s142, hinv142, h_v447⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 h_v445 dropping h_v446 he_v447 e_v447 v446
          step as ⟨e_v448, he_v448⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v448 (by rw [he_v448]; rfl) h_v445 h_v447 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v448, s143, hinv143, h_v448⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 dropping h_v445 h_v447 he_v448 e_v448 v445 v447
          ite_done hinv143 hG with (eo_ite_true_rep _ hx_445 h_v448)
        · ite_branch hbv_445
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v449, s140, hinv140, h_v449⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 dropping
          step as ⟨e_v450, he_v450⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v450 (by rw [he_v450]; rfl) h_v449 h_v4 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v450, s141, hinv141, h_v450⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 dropping h_v449 he_v450 e_v450 v449
          ite_done hinv141 hG with (eo_ite_false_rep _ hx_445 h_v450)
        · ite_branch hbv_445
          ite_stuck hinv139 hG with hx_445)
      store_step with h_ite_v451 as ⟨v451, s140, hinv140, h_v451⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 dropping h_ite_v451
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s140 0#u32 (0) (by rfl) hinv140 h64 as ⟨v452, s141, hinv141, h_v452⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 h_v444 h_v451 dropping
      step as ⟨e_v453, he_v453⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s141 e_v453 (by rw [he_v453]; rfl) h_v444 h_v451 h_v452 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v453, s142, hinv142, h_v453⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 h_v443 dropping h_v444 h_v451 h_v452 he_v453 e_v453 v444 v451 v452
      step as ⟨e_v454, he_v454⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s142 e_v454 (by rw [he_v454]; rfl) h_v443 h_v453 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v454, s143, hinv143, h_v454⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 dropping h_v443 h_v453 he_v454 e_v454 v443 v453
      store_step with ih.eo__24str_5fflatten s143 v454 _ hinv143 h64 (hG.rem hrem) h_v454 as ⟨v455, s144, hinv144, h_v455⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v442 dropping h_v454 v454
      step as ⟨e_v456, he_v456⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s144 e_v456 (by rw [he_v456]; rfl) h_v442 h_v455 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v456, s145, hinv145, h_v456⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping h_v442 h_v455 he_v456 e_v456 v442 v455
      ite_done hinv145 hG with (eo_ite_true_rep _ hx_442 h_v456)
    · ite_branch hbv_442
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s136 hinv136 h64 as ⟨v457, s137, hinv137, h_v457⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s137 hinv137 h64 as ⟨v458, s138, hinv138, h_v458⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 dropping
      have h_ite_v465 := (show if_35_eo__24eo_5fprog_5fconcat_5fcprop s138 a0 v4 ⦃ r s' => s'.Inv ∧ s138.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_35_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s138
        rcases Store.boolean_value_term h_a0 with ⟨hx_459, hbv_459⟩ | ⟨hx_459, hbv_459⟩ | ⟨hx_459, hbv_459⟩
        · ite_branch hbv_459
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v459, s139, hinv139, h_v459⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v460, s140, hinv140, h_v460⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 h_v459 dropping
          step as ⟨e_v461, he_v461⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v461 (by rw [he_v461]; rfl) h_v460 h_v4 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v461, s141, hinv141, h_v461⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 h_v459 dropping h_v460 he_v461 e_v461 v460
          step as ⟨e_v462, he_v462⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s141 e_v462 (by rw [he_v462]; rfl) h_v459 h_v461 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v462, s142, hinv142, h_v462⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 dropping h_v459 h_v461 he_v462 e_v462 v459 v461
          ite_done hinv142 hG with (eo_ite_true_rep _ hx_459 h_v462)
        · ite_branch hbv_459
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v463, s139, hinv139, h_v463⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 dropping
          step as ⟨e_v464, he_v464⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s139 e_v464 (by rw [he_v464]; rfl) h_v463 h_v4 hinv139 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v464, s140, hinv140, h_v464⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 dropping h_v463 he_v464 e_v464 v463
          ite_done hinv140 hG with (eo_ite_false_rep _ hx_459 h_v464)
        · ite_branch hbv_459
          ite_stuck hinv138 hG with hx_459)
      store_step with h_ite_v465 as ⟨v465, s139, hinv139, h_v465⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 dropping h_ite_v465
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s139 0#u32 (0) (by rfl) hinv139 h64 as ⟨v466, s140, hinv140, h_v466⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 h_v458 h_v465 dropping
      step as ⟨e_v467, he_v467⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s140 e_v467 (by rw [he_v467]; rfl) h_v458 h_v465 h_v466 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v467, s141, hinv141, h_v467⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v457 dropping h_v458 h_v465 h_v466 he_v467 e_v467 v458 v465 v466
      step as ⟨e_v468, he_v468⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v468 (by rw [he_v468]; rfl) h_v457 h_v467 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v468, s142, hinv142, h_v468⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping h_v457 h_v467 he_v468 e_v468 v457 v467
      store_step with ih.eo__24str_5fflatten s142 v468 _ hinv142 h64 (hG.rem hrem) h_v468 as ⟨v469, s143, hinv143, h_v469⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping h_v468 v468
      ite_done hinv143 hG with (eo_ite_false_rep _ hx_442 h_v469)
    · ite_branch hbv_442
      ite_stuck hinv136 hG with hx_442)
  store_step with h_ite_v470 as ⟨v470, s137, hinv137, h_v470⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping h_ite_v470 hinv136 s136
  store_step with ih.eo__24str_5ftail s137 v470 _ hinv137 h64 (hG.rem hrem) h_v470 as ⟨v471, s138, hinv138, h_v471⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping h_v470 hinv137 s137 v470
  have h_ite_v500 := (show if_39_eo__24eo_5fprog_5fconcat_5fcprop s138 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s138.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_39_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s138
    rcases Store.boolean_value_term h_a0 with ⟨hx_472, hbv_472⟩ | ⟨hx_472, hbv_472⟩ | ⟨hx_472, hbv_472⟩
    · ite_branch hbv_472
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v472, s139, hinv139, h_v472⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v473, s140, hinv140, h_v473⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v474, s141, hinv141, h_v474⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 dropping
      have h_ite_v481 := (show if_37_eo__24eo_5fprog_5fconcat_5fcprop s141 a0 v7 ⦃ r s' => s'.Inv ∧ s141.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_37_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s141
        rcases Store.boolean_value_term h_a0 with ⟨hx_475, hbv_475⟩ | ⟨hx_475, hbv_475⟩ | ⟨hx_475, hbv_475⟩
        · ite_branch hbv_475
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s141 hinv141 h64 as ⟨v475, s142, hinv142, h_v475⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s142 hinv142 h64 as ⟨v476, s143, hinv143, h_v476⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 h_v475 dropping
          step as ⟨e_v477, he_v477⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s143 e_v477 (by rw [he_v477]; rfl) h_v476 h_v7 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v477, s144, hinv144, h_v477⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 h_v475 dropping h_v476 he_v477 e_v477 v476
          step as ⟨e_v478, he_v478⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s144 e_v478 (by rw [he_v478]; rfl) h_v475 h_v477 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v478, s145, hinv145, h_v478⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 dropping h_v475 h_v477 he_v478 e_v478 v475 v477
          ite_done hinv145 hG with (eo_ite_true_rep _ hx_475 h_v478)
        · ite_branch hbv_475
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s141 hinv141 h64 as ⟨v479, s142, hinv142, h_v479⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 dropping
          step as ⟨e_v480, he_v480⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s142 e_v480 (by rw [he_v480]; rfl) h_v479 h_v7 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v480, s143, hinv143, h_v480⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 dropping h_v479 he_v480 e_v480 v479
          ite_done hinv143 hG with (eo_ite_false_rep _ hx_475 h_v480)
        · ite_branch hbv_475
          ite_stuck hinv141 hG with hx_475)
      store_step with h_ite_v481 as ⟨v481, s142, hinv142, h_v481⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 dropping h_ite_v481
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s142 1#u32 (1) (by rfl) hinv142 h64 as ⟨v482, s143, hinv143, h_v482⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 h_v474 h_v481 dropping
      step as ⟨e_v483, he_v483⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s143 e_v483 (by rw [he_v483]; rfl) h_v474 h_v481 h_v482 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v483, s144, hinv144, h_v483⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 h_v473 dropping h_v474 h_v481 h_v482 he_v483 e_v483 v474 v481 v482
      step as ⟨e_v484, he_v484⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s144 e_v484 (by rw [he_v484]; rfl) h_v473 h_v483 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v484, s145, hinv145, h_v484⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 dropping h_v473 h_v483 he_v484 e_v484 v473 v483
      store_step with ih.eo__24str_5fflatten s145 v484 _ hinv145 h64 (hG.rem hrem) h_v484 as ⟨v485, s146, hinv146, h_v485⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v472 dropping h_v484 v484
      step as ⟨e_v486, he_v486⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s146 e_v486 (by rw [he_v486]; rfl) h_v472 h_v485 hinv146 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v486, s147, hinv147, h_v486⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 dropping h_v472 h_v485 he_v486 e_v486 v472 v485
      ite_done hinv147 hG with (eo_ite_true_rep _ hx_472 h_v486)
    · ite_branch hbv_472
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v487, s139, hinv139, h_v487⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v488, s140, hinv140, h_v488⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 dropping
      have h_ite_v495 := (show if_38_eo__24eo_5fprog_5fconcat_5fcprop s140 a0 v7 ⦃ r s' => s'.Inv ∧ s140.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_38_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s140
        rcases Store.boolean_value_term h_a0 with ⟨hx_489, hbv_489⟩ | ⟨hx_489, hbv_489⟩ | ⟨hx_489, hbv_489⟩
        · ite_branch hbv_489
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v489, s141, hinv141, h_v489⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s141 hinv141 h64 as ⟨v490, s142, hinv142, h_v490⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 h_v489 dropping
          step as ⟨e_v491, he_v491⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s142 e_v491 (by rw [he_v491]; rfl) h_v490 h_v7 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v491, s143, hinv143, h_v491⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 h_v489 dropping h_v490 he_v491 e_v491 v490
          step as ⟨e_v492, he_v492⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v492 (by rw [he_v492]; rfl) h_v489 h_v491 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v492, s144, hinv144, h_v492⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 dropping h_v489 h_v491 he_v492 e_v492 v489 v491
          ite_done hinv144 hG with (eo_ite_true_rep _ hx_489 h_v492)
        · ite_branch hbv_489
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v493, s141, hinv141, h_v493⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 dropping
          step as ⟨e_v494, he_v494⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v494 (by rw [he_v494]; rfl) h_v493 h_v7 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v494, s142, hinv142, h_v494⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 dropping h_v493 he_v494 e_v494 v493
          ite_done hinv142 hG with (eo_ite_false_rep _ hx_489 h_v494)
        · ite_branch hbv_489
          ite_stuck hinv140 hG with hx_489)
      store_step with h_ite_v495 as ⟨v495, s141, hinv141, h_v495⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 dropping h_ite_v495
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s141 1#u32 (1) (by rfl) hinv141 h64 as ⟨v496, s142, hinv142, h_v496⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 h_v488 h_v495 dropping
      step as ⟨e_v497, he_v497⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s142 e_v497 (by rw [he_v497]; rfl) h_v488 h_v495 h_v496 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v497, s143, hinv143, h_v497⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 h_v487 dropping h_v488 h_v495 h_v496 he_v497 e_v497 v488 v495 v496
      step as ⟨e_v498, he_v498⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s143 e_v498 (by rw [he_v498]; rfl) h_v487 h_v497 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v498, s144, hinv144, h_v498⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 dropping h_v487 h_v497 he_v498 e_v498 v487 v497
      store_step with ih.eo__24str_5fflatten s144 v498 _ hinv144 h64 (hG.rem hrem) h_v498 as ⟨v499, s145, hinv145, h_v499⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 dropping h_v498 v498
      ite_done hinv145 hG with (eo_ite_false_rep _ hx_472 h_v499)
    · ite_branch hbv_472
      ite_stuck hinv138 hG with hx_472)
  store_step with h_ite_v500 as ⟨v500, s139, hinv139, h_v500⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 h_v471 dropping h_ite_v500 hinv138 s138
  store_step with ih.eo__24str_5foverlap_5frec s139 v471 v500 _ _ hinv139 h64 (hG.rem hrem) h_v471 h_v500 as ⟨v501, s140, hinv140, h_v501⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 h_v441 dropping h_v471 h_v500 hinv139 s139 v471 v500
  step as ⟨e_v502, he_v502⟩
  store_step with Store.builtin_spec_add s140 e_v502 (by rw [he_v502]; rfl) h_v441 h_v501 hinv140 h64 as ⟨v502, s141, hinv141, h_v502⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v440 dropping h_v441 h_v501 he_v502 hinv140 e_v502 s140 v441 v501
  store_step with Store.apply_mk_rep s141 v440 v502 _ _ hinv141 h64 h_v440 h_v502 as ⟨v503, s142, hinv142, h_v503⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 dropping h_v440 h_v502 hinv141 s141 v440 v502
  store_step with Store.apply_mk_rep s142 v426 v503 _ _ hinv142 h64 h_v426 h_v503 as ⟨v504, s143, hinv143, h_v504⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 dropping h_v426 h_v503 hinv142 s142 v426 v503
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s143 1#u32 (1) (by rfl) hinv143 h64 as ⟨v505, s144, hinv144, h_v505⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 dropping hinv143 s143
  have h_ite_v534 := (show if_42_eo__24eo_5fprog_5fconcat_5fcprop s144 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s144.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_42_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s144
    rcases Store.boolean_value_term h_a0 with ⟨hx_506, hbv_506⟩ | ⟨hx_506, hbv_506⟩ | ⟨hx_506, hbv_506⟩
    · ite_branch hbv_506
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s144 hinv144 h64 as ⟨v506, s145, hinv145, h_v506⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s145 hinv145 h64 as ⟨v507, s146, hinv146, h_v507⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s146 hinv146 h64 as ⟨v508, s147, hinv147, h_v508⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 dropping
      have h_ite_v515 := (show if_40_eo__24eo_5fprog_5fconcat_5fcprop s147 a0 v4 ⦃ r s' => s'.Inv ∧ s147.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_40_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s147
        rcases Store.boolean_value_term h_a0 with ⟨hx_509, hbv_509⟩ | ⟨hx_509, hbv_509⟩ | ⟨hx_509, hbv_509⟩
        · ite_branch hbv_509
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s147 hinv147 h64 as ⟨v509, s148, hinv148, h_v509⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s148 hinv148 h64 as ⟨v510, s149, hinv149, h_v510⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 h_v509 dropping
          step as ⟨e_v511, he_v511⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s149 e_v511 (by rw [he_v511]; rfl) h_v510 h_v4 hinv149 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v511, s150, hinv150, h_v511⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 h_v509 dropping h_v510 he_v511 e_v511 v510
          step as ⟨e_v512, he_v512⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s150 e_v512 (by rw [he_v512]; rfl) h_v509 h_v511 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v512, s151, hinv151, h_v512⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 dropping h_v509 h_v511 he_v512 e_v512 v509 v511
          ite_done hinv151 hG with (eo_ite_true_rep _ hx_509 h_v512)
        · ite_branch hbv_509
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s147 hinv147 h64 as ⟨v513, s148, hinv148, h_v513⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 dropping
          step as ⟨e_v514, he_v514⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s148 e_v514 (by rw [he_v514]; rfl) h_v513 h_v4 hinv148 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v514, s149, hinv149, h_v514⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 dropping h_v513 he_v514 e_v514 v513
          ite_done hinv149 hG with (eo_ite_false_rep _ hx_509 h_v514)
        · ite_branch hbv_509
          ite_stuck hinv147 hG with hx_509)
      store_step with h_ite_v515 as ⟨v515, s148, hinv148, h_v515⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 dropping h_ite_v515
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s148 0#u32 (0) (by rfl) hinv148 h64 as ⟨v516, s149, hinv149, h_v516⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 h_v508 h_v515 dropping
      step as ⟨e_v517, he_v517⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s149 e_v517 (by rw [he_v517]; rfl) h_v508 h_v515 h_v516 hinv149 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v517, s150, hinv150, h_v517⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 h_v507 dropping h_v508 h_v515 h_v516 he_v517 e_v517 v508 v515 v516
      step as ⟨e_v518, he_v518⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s150 e_v518 (by rw [he_v518]; rfl) h_v507 h_v517 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v518, s151, hinv151, h_v518⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 dropping h_v507 h_v517 he_v518 e_v518 v507 v517
      store_step with ih.eo__24str_5fflatten s151 v518 _ hinv151 h64 (hG.rem hrem) h_v518 as ⟨v519, s152, hinv152, h_v519⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v506 dropping h_v518 v518
      step as ⟨e_v520, he_v520⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s152 e_v520 (by rw [he_v520]; rfl) h_v506 h_v519 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v520, s153, hinv153, h_v520⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping h_v506 h_v519 he_v520 e_v520 v506 v519
      ite_done hinv153 hG with (eo_ite_true_rep _ hx_506 h_v520)
    · ite_branch hbv_506
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s144 hinv144 h64 as ⟨v521, s145, hinv145, h_v521⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s145 hinv145 h64 as ⟨v522, s146, hinv146, h_v522⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 dropping
      have h_ite_v529 := (show if_41_eo__24eo_5fprog_5fconcat_5fcprop s146 a0 v4 ⦃ r s' => s'.Inv ∧ s146.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_41_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s146
        rcases Store.boolean_value_term h_a0 with ⟨hx_523, hbv_523⟩ | ⟨hx_523, hbv_523⟩ | ⟨hx_523, hbv_523⟩
        · ite_branch hbv_523
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s146 hinv146 h64 as ⟨v523, s147, hinv147, h_v523⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s147 hinv147 h64 as ⟨v524, s148, hinv148, h_v524⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 h_v523 dropping
          step as ⟨e_v525, he_v525⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s148 e_v525 (by rw [he_v525]; rfl) h_v524 h_v4 hinv148 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v525, s149, hinv149, h_v525⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 h_v523 dropping h_v524 he_v525 e_v525 v524
          step as ⟨e_v526, he_v526⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s149 e_v526 (by rw [he_v526]; rfl) h_v523 h_v525 hinv149 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v526, s150, hinv150, h_v526⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 dropping h_v523 h_v525 he_v526 e_v526 v523 v525
          ite_done hinv150 hG with (eo_ite_true_rep _ hx_523 h_v526)
        · ite_branch hbv_523
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s146 hinv146 h64 as ⟨v527, s147, hinv147, h_v527⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 dropping
          step as ⟨e_v528, he_v528⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s147 e_v528 (by rw [he_v528]; rfl) h_v527 h_v4 hinv147 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v528, s148, hinv148, h_v528⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 dropping h_v4 h_v527 he_v528 e_v528 v4 v527
          ite_done hinv148 hG with (eo_ite_false_rep _ hx_523 h_v528)
        · ite_branch hbv_523
          ite_stuck hinv146 hG with hx_523)
      store_step with h_ite_v529 as ⟨v529, s147, hinv147, h_v529⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 dropping h_ite_v529 v4
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s147 0#u32 (0) (by rfl) hinv147 h64 as ⟨v530, s148, hinv148, h_v530⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 h_v522 h_v529 dropping
      step as ⟨e_v531, he_v531⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s148 e_v531 (by rw [he_v531]; rfl) h_v522 h_v529 h_v530 hinv148 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v531, s149, hinv149, h_v531⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v521 dropping h_v522 h_v529 h_v530 he_v531 e_v531 v522 v529 v530
      step as ⟨e_v532, he_v532⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s149 e_v532 (by rw [he_v532]; rfl) h_v521 h_v531 hinv149 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v532, s150, hinv150, h_v532⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping h_v521 h_v531 he_v532 e_v532 v521 v531
      store_step with ih.eo__24str_5fflatten s150 v532 _ hinv150 h64 (hG.rem hrem) h_v532 as ⟨v533, s151, hinv151, h_v533⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping h_v532 v532
      ite_done hinv151 hG with (eo_ite_false_rep _ hx_506 h_v533)
    · ite_branch hbv_506
      ite_stuck hinv144 hG with hx_506)
  store_step with h_ite_v534 as ⟨v534, s145, hinv145, h_v534⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping h_ite_v534 hinv144 s144 v4
  store_step with ih.eo__24str_5ftail s145 v534 _ hinv145 h64 (hG.rem hrem) h_v534 as ⟨v535, s146, hinv146, h_v535⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping h_v534 hinv145 s145 v534
  have h_ite_v564 := (show if_45_eo__24eo_5fprog_5fconcat_5fcprop s146 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s146.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_45_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s146
    rcases Store.boolean_value_term h_a0 with ⟨hx_536, hbv_536⟩ | ⟨hx_536, hbv_536⟩ | ⟨hx_536, hbv_536⟩
    · ite_branch hbv_536
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s146 hinv146 h64 as ⟨v536, s147, hinv147, h_v536⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s147 hinv147 h64 as ⟨v537, s148, hinv148, h_v537⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s148 hinv148 h64 as ⟨v538, s149, hinv149, h_v538⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 dropping
      have h_ite_v545 := (show if_43_eo__24eo_5fprog_5fconcat_5fcprop s149 a0 v7 ⦃ r s' => s'.Inv ∧ s149.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_43_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s149
        rcases Store.boolean_value_term h_a0 with ⟨hx_539, hbv_539⟩ | ⟨hx_539, hbv_539⟩ | ⟨hx_539, hbv_539⟩
        · ite_branch hbv_539
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s149 hinv149 h64 as ⟨v539, s150, hinv150, h_v539⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s150 hinv150 h64 as ⟨v540, s151, hinv151, h_v540⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 h_v539 dropping
          step as ⟨e_v541, he_v541⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s151 e_v541 (by rw [he_v541]; rfl) h_v540 h_v7 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v541, s152, hinv152, h_v541⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 h_v539 dropping h_v540 he_v541 e_v541 v540
          step as ⟨e_v542, he_v542⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s152 e_v542 (by rw [he_v542]; rfl) h_v539 h_v541 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v542, s153, hinv153, h_v542⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 dropping h_v539 h_v541 he_v542 e_v542 v539 v541
          ite_done hinv153 hG with (eo_ite_true_rep _ hx_539 h_v542)
        · ite_branch hbv_539
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s149 hinv149 h64 as ⟨v543, s150, hinv150, h_v543⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 dropping
          step as ⟨e_v544, he_v544⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s150 e_v544 (by rw [he_v544]; rfl) h_v543 h_v7 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v544, s151, hinv151, h_v544⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 dropping h_v543 he_v544 e_v544 v543
          ite_done hinv151 hG with (eo_ite_false_rep _ hx_539 h_v544)
        · ite_branch hbv_539
          ite_stuck hinv149 hG with hx_539)
      store_step with h_ite_v545 as ⟨v545, s150, hinv150, h_v545⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 dropping h_ite_v545
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s150 1#u32 (1) (by rfl) hinv150 h64 as ⟨v546, s151, hinv151, h_v546⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 h_v538 h_v545 dropping
      step as ⟨e_v547, he_v547⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s151 e_v547 (by rw [he_v547]; rfl) h_v538 h_v545 h_v546 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v547, s152, hinv152, h_v547⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 h_v537 dropping h_v538 h_v545 h_v546 he_v547 e_v547 v538 v545 v546
      step as ⟨e_v548, he_v548⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s152 e_v548 (by rw [he_v548]; rfl) h_v537 h_v547 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v548, s153, hinv153, h_v548⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 dropping h_v537 h_v547 he_v548 e_v548 v537 v547
      store_step with ih.eo__24str_5fflatten s153 v548 _ hinv153 h64 (hG.rem hrem) h_v548 as ⟨v549, s154, hinv154, h_v549⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v536 dropping h_v548 v548
      step as ⟨e_v550, he_v550⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s154 e_v550 (by rw [he_v550]; rfl) h_v536 h_v549 hinv154 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v550, s155, hinv155, h_v550⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 dropping h_v536 h_v549 he_v550 e_v550 v536 v549
      ite_done hinv155 hG with (eo_ite_true_rep _ hx_536 h_v550)
    · ite_branch hbv_536
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s146 hinv146 h64 as ⟨v551, s147, hinv147, h_v551⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s147 hinv147 h64 as ⟨v552, s148, hinv148, h_v552⟩ growing hG carrying h_a0 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 dropping
      have h_ite_v559 := (show if_44_eo__24eo_5fprog_5fconcat_5fcprop s148 a0 v7 ⦃ r s' => s'.Inv ∧ s148.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_44_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s148
        rcases Store.boolean_value_term h_a0 with ⟨hx_553, hbv_553⟩ | ⟨hx_553, hbv_553⟩ | ⟨hx_553, hbv_553⟩
        · ite_branch hbv_553
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s148 hinv148 h64 as ⟨v553, s149, hinv149, h_v553⟩ growing hG carrying h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 dropping h_a0
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s149 hinv149 h64 as ⟨v554, s150, hinv150, h_v554⟩ growing hG carrying h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 h_v553 dropping
          step as ⟨e_v555, he_v555⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s150 e_v555 (by rw [he_v555]; rfl) h_v554 h_v7 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v555, s151, hinv151, h_v555⟩ growing hG carrying h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 h_v553 dropping h_v554 he_v555 e_v555 v554
          step as ⟨e_v556, he_v556⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s151 e_v556 (by rw [he_v556]; rfl) h_v553 h_v555 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v556, s152, hinv152, h_v556⟩ growing hG carrying h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 dropping h_v553 h_v555 he_v556 e_v556 v553 v555
          ite_done hinv152 hG with (eo_ite_true_rep _ hx_553 h_v556)
        · ite_branch hbv_553
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s148 hinv148 h64 as ⟨v557, s149, hinv149, h_v557⟩ growing hG carrying h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 dropping h_a0
          step as ⟨e_v558, he_v558⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s149 e_v558 (by rw [he_v558]; rfl) h_v557 h_v7 hinv149 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v558, s150, hinv150, h_v558⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 dropping h_v557 h_v7 he_v558 e_v558 v557 v7
          ite_done hinv150 hG with (eo_ite_false_rep _ hx_553 h_v558)
        · ite_branch hbv_553
          ite_stuck hinv148 hG with hx_553)
      store_step with h_ite_v559 as ⟨v559, s149, hinv149, h_v559⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 dropping h_a0 h_ite_v559 v7
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s149 1#u32 (1) (by rfl) hinv149 h64 as ⟨v560, s150, hinv150, h_v560⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 h_v552 h_v559 dropping
      step as ⟨e_v561, he_v561⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s150 e_v561 (by rw [he_v561]; rfl) h_v552 h_v559 h_v560 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v561, s151, hinv151, h_v561⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 h_v551 dropping h_v552 h_v559 h_v560 he_v561 e_v561 v552 v559 v560
      step as ⟨e_v562, he_v562⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s151 e_v562 (by rw [he_v562]; rfl) h_v551 h_v561 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v562, s152, hinv152, h_v562⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 dropping h_v551 h_v561 he_v562 e_v562 v551 v561
      store_step with ih.eo__24str_5fflatten s152 v562 _ hinv152 h64 (hG.rem hrem) h_v562 as ⟨v563, s153, hinv153, h_v563⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 dropping h_v562 v562
      ite_done hinv153 hG with (eo_ite_false_rep _ hx_536 h_v563)
    · ite_branch hbv_536
      ite_stuck hinv146 hG with hx_536)
  store_step with h_ite_v564 as ⟨v564, s147, hinv147, h_v564⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 h_v535 dropping h_ite_v564 hinv146 s146 v7
  store_step with ih.eo__24str_5foverlap_5frec s147 v535 v564 _ _ hinv147 h64 (hG.rem hrem) h_v535 h_v564 as ⟨v565, s148, hinv148, h_v565⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 h_v505 dropping h_v535 h_v564 hinv147 s147 v535 v564
  step as ⟨e_v566, he_v566⟩
  store_step with Store.builtin_spec_add s148 e_v566 (by rw [he_v566]; rfl) h_v505 h_v565 hinv148 h64 as ⟨v566, s149, hinv149, h_v566⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v504 dropping h_v505 h_v565 he_v566 hinv148 e_v566 s148 v505 v565
  store_step with Store.apply_mk_rep s149 v504 v566 _ _ hinv149 h64 h_v504 h_v566 as ⟨v567, s150, hinv150, h_v567⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 dropping h_v504 h_v566 hinv149 s149 v504 v566
  store_step with Store.apply_mk_rep s150 v414 v567 _ _ hinv150 h64 h_v414 h_v567 as ⟨v568, s151, hinv151, h_v568⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 dropping h_v414 h_v567 hinv150 s150 v414 v567
  store_step with Store.apply_mk_rep s151 v413 v568 _ _ hinv151 h64 h_v413 h_v568 as ⟨v569, s152, hinv152, h_v569⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 h_v409 dropping h_v413 h_v568 hinv151 s151 v413 v568
  store_step with Store.apply_mk_rep s152 v409 v569 _ _ hinv152 h64 h_v409 h_v569 as ⟨v570, s153, hinv153, h_v570⟩ growing hG carrying h_v248 h_v403 h_v404 h_v405 dropping h_v409 h_v569 hinv152 s152 v409 v569
  store_step with Store.apply_mk_rep s153 v405 v570 _ _ hinv153 h64 h_v405 h_v570 as ⟨v571, s154, hinv154, h_v571⟩ growing hG carrying h_v248 h_v403 h_v404 dropping h_v405 h_v570 hinv153 s153 v405 v570
  store_step with ih.eo__24eo_5ftypeof s154 v571 _ hinv154 h64 (hG.rem hrem) h_v571 as ⟨v572, s155, hinv155, h_v572⟩ growing hG carrying h_v248 h_v403 h_v404 dropping h_v571 hinv154 s154 v571
  store_step with ih.eo__24eo_5fnil s155 v404 v572 _ _ hinv155 h64 (hG.rem hrem) h_v404 h_v572 as ⟨v573, s156, hinv156, h_v573⟩ growing hG carrying h_v248 h_v403 dropping h_v404 h_v572 hinv155 s155 v404 v572
  store_step with Store.apply_mk_rep s156 v403 v573 _ _ hinv156 h64 h_v403 h_v573 as ⟨v574, s157, hinv157, h_v574⟩ growing hG carrying h_v248 dropping h_v403 h_v573 hinv156 s156 v403 v573
  store_step with Store.apply_mk_rep s157 v248 v574 _ _ hinv157 h64 h_v248 h_v574 as ⟨v575, s158, hinv158, h_v575⟩ growing hG carrying dropping h_v248 h_v574 hinv157 s157 v248 v574
  tail_done hinv158 hG with h_v575

set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_85 (n : Nat) (ih : Specs n) (s106 : Store) (v370 v399 v340 v339 v249 v24 a0 v4 v7 v248 : Term) {x_v370 x_v399 x_v340 x_v339 x_v24 x_a0 x_v4 x_v7 x_v248 : Eo.Term}
    (hinv106 : s106.Inv) (h64 : Platform64) (hrem : s106.remaining ≤ n) (h_v370 : Represents.rep s106 v370 x_v370) (h_v399 : Represents.rep s106 v399 x_v399) (h_v340 : Represents.rep s106 v340 x_v340) (h_v339 : Represents.rep s106 v339 x_v339) (h_v249 : Represents.rep s106 v249 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v24 : Represents.rep s106 v24 x_v24) (h_a0 : Represents.rep s106 a0 x_a0) (h_v4 : Represents.rep s106 v4 x_v4) (h_v7 : Represents.rep s106 v7 x_v7) (h_v248 : Represents.rep s106 v248 x_v248) (hn_v340 : x_v340 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    more_85_eo__24eo_5fprog_5fconcat_5fcprop s106 v370 v399 v340 v339 v249 v24 a0 v4 v7 v248 ⦃ r s' => s'.Inv ∧ s106.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v248 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply x_v339 (Eo.__eo_add x_v340 (__str_overlap_rec x_v370 x_v399)))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_85_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s106
  store_step with ih.eo__24str_5foverlap_5frec s106 v370 v399 _ _ hinv106 h64 (hG.rem hrem) h_v370 h_v399 as ⟨v400, s107, hinv107, h_v400⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping h_v370 h_v399 hinv106 s106 v370 v399
  step as ⟨e_v401, he_v401⟩
  store_step with Store.builtin_spec_add s107 e_v401 (by rw [he_v401]; rfl) h_v340 h_v400 hinv107 h64 as ⟨v401, s108, hinv108, h_v401⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 dropping h_v340 h_v400 he_v401 hinv107 e_v401 s107 v400
  store_step with Store.apply_mk_rep s108 v339 v401 _ _ hinv108 h64 h_v339 h_v401 as ⟨v402, s109, hinv109, h_v402⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 dropping h_v339 h_v401 hinv108 s108 v339 v401
  store_step with Store.apply_mk_rep s109 v249 v402 _ _ hinv109 h64 h_v249 h_v402 as ⟨v403, s110, hinv110, h_v403⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 dropping h_v249 h_v402 hinv109 s109 v249 v402
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v404, s111, hinv111, h_v404⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 dropping hinv110 s110
  store_step with CtorSpec.eo__40purify.constant s111 hinv111 h64 as ⟨v405, s112, hinv112, h_v405⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 dropping hinv111 s111
  store_step with CtorSpec.eo_str_2esubstr.constant s112 hinv112 h64 as ⟨v406, s113, hinv113, h_v406⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 h_v405 dropping hinv112 s112
  store_step with Store.apply_rep s113 v406 v24 _ _ hinv113 h64 h_v406 h_v24 (by ns_tac) (by ns_tac) as ⟨v407, s114, hinv114, h_v407⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 h_v405 dropping h_v406 hinv113 s113 v406
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s114 0#u32 (0) (by rfl) hinv114 h64 as ⟨v408, s115, hinv115, h_v408⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 h_v405 h_v407 dropping hinv114 s114
  store_step with Store.apply_rep s115 v407 v408 _ _ hinv115 h64 h_v407 h_v408 (by ns_tac) (by ns_tac) as ⟨v409, s116, hinv116, h_v409⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 h_v405 dropping h_v407 h_v408 hinv115 s115 v407 v408
  store_step with CtorSpec.eo__2d.constant s116 hinv116 h64 as ⟨v410, s117, hinv117, h_v410⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 h_v405 h_v409 dropping hinv116 s116
  store_step with CtorSpec.eo_str_2elen.constant s117 hinv117 h64 as ⟨v411, s118, hinv118, h_v411⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v403 h_v404 h_v405 h_v409 h_v410 dropping hinv117 s117
  store_step with Store.apply_rep s118 v411 v24 _ _ hinv118 h64 h_v411 h_v24 (by ns_tac) (by ns_tac) as ⟨v412, s119, hinv119, h_v412⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v410 dropping h_v24 h_v411 hinv118 s118 v24 v411
  store_step with Store.apply_rep s119 v410 v412 _ _ hinv119 h64 h_v410 h_v412 (by ns_tac) (by ns_tac) as ⟨v413, s120, hinv120, h_v413⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 dropping h_v410 h_v412 hinv119 s119 v410 v412
  store_step with CtorSpec.eo_str_2elen.constant s120 hinv120 h64 as ⟨v414, s121, hinv121, h_v414⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 dropping hinv120 s120
  store_step with CtorSpec.eo_str_2esubstr.constant s121 hinv121 h64 as ⟨v415, s122, hinv122, h_v415⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 dropping hinv121 s121
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s122 hinv122 h64 as ⟨v416, s123, hinv123, h_v416⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 dropping hinv122 s122
  have h_ite_v423 := (show if_32_eo__24eo_5fprog_5fconcat_5fcprop s123 a0 v4 ⦃ r s' => s'.Inv ∧ s123.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_32_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s123
    rcases Store.boolean_value_term h_a0 with ⟨hx_417, hbv_417⟩ | ⟨hx_417, hbv_417⟩ | ⟨hx_417, hbv_417⟩
    · ite_branch hbv_417
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v417, s124, hinv124, h_v417⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v418, s125, hinv125, h_v418⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 h_v417 dropping
      step as ⟨e_v419, he_v419⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v419 (by rw [he_v419]; rfl) h_v418 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v419, s126, hinv126, h_v419⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 h_v417 dropping h_v418 he_v419 e_v419 v418
      step as ⟨e_v420, he_v420⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s126 e_v420 (by rw [he_v420]; rfl) h_v417 h_v419 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v420, s127, hinv127, h_v420⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 dropping h_v417 h_v419 he_v420 e_v420 v417 v419
      ite_done hinv127 hG with (eo_ite_true_rep _ hx_417 h_v420)
    · ite_branch hbv_417
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v421, s124, hinv124, h_v421⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 dropping
      step as ⟨e_v422, he_v422⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s124 e_v422 (by rw [he_v422]; rfl) h_v421 h_v4 hinv124 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v422, s125, hinv125, h_v422⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 dropping h_v421 he_v422 e_v422 v421
      ite_done hinv125 hG with (eo_ite_false_rep _ hx_417 h_v422)
    · ite_branch hbv_417
      ite_stuck hinv123 hG with hx_417)
  store_step with h_ite_v423 as ⟨v423, s124, hinv124, h_v423⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 dropping h_ite_v423 hinv123 s123
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s124 0#u32 (0) (by rfl) hinv124 h64 as ⟨v424, s125, hinv125, h_v424⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 h_v416 h_v423 dropping hinv124 s124
  step as ⟨e_v425, he_v425⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s125 e_v425 (by rw [he_v425]; rfl) h_v416 h_v423 h_v424 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v425, s126, hinv126, h_v425⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v415 dropping h_v416 h_v423 h_v424 he_v425 hinv125 e_v425 s125 v416 v423 v424
  store_step with Store.apply_mk_rep s126 v415 v425 _ _ hinv126 h64 h_v415 h_v425 as ⟨v426, s127, hinv127, h_v426⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 dropping h_v415 h_v425 hinv126 s126 v415 v425
  store_step with CtorSpec.eo__2d.constant s127 hinv127 h64 as ⟨v427, s128, hinv128, h_v427⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 dropping hinv127 s127
  store_step with CtorSpec.eo_str_2elen.constant s128 hinv128 h64 as ⟨v428, s129, hinv129, h_v428⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 dropping hinv128 s128
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s129 hinv129 h64 as ⟨v429, s130, hinv130, h_v429⟩ growing hG carrying h_a0 h_v4 h_v7 h_v248 h_v403 h_v404 h_v405 h_v409 h_v413 h_v414 h_v426 h_v427 h_v428 dropping hinv129 s129
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_87 n ih s130 a0 v4 v429 v428 v427 v7 v426 v414 v413 v409 v405 v404 v403 v248 hinv130 h64 (hG.rem hrem) h_a0 h_v4 h_v429 h_v428 h_v427 h_v7 h_v426 h_v414 h_v413 h_v409 h_v405 h_v404 h_v403 h_v248 hn_a0 hn_v4 hn_v7 (by ns_tac) (by ns_tac) unfolding more_87_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v575, s158, hinv158, h_v575⟩ growing hG
  tail_done hinv158 hG with h_v575

set_option maxHeartbeats 4440000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_83 (n : Nat) (ih : Specs n) (s82 : Store) (a0 v4 v251 v250 v7 v249 v24 v248 : Term) {x_a0 x_v4 x_v7 x_v24 x_v248 : Eo.Term}
    (hinv82 : s82.Inv) (h64 : Platform64) (hrem : s82.remaining ≤ n) (h_a0 : Represents.rep s82 a0 x_a0) (h_v4 : Represents.rep s82 v4 x_v4) (h_v251 : Represents.rep s82 v251 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v250 : Represents.rep s82 v250 (Eo.Term.UOp Eo.UserOp.str_substr)) (h_v7 : Represents.rep s82 v7 x_v7) (h_v249 : Represents.rep s82 v249 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v24 : Represents.rep s82 v24 x_v24) (h_v248 : Represents.rep s82 v248 x_v248) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) :
    more_83_eo__24eo_5fprog_5fconcat_5fcprop s82 a0 v4 v251 v250 v7 v249 v24 v248 ⦃ r s' => s'.Inv ∧ s82.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v248 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_83_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s82
  have h_ite_v258 := (show if_18_eo__24eo_5fprog_5fconcat_5fcprop s82 a0 v4 ⦃ r s' => s'.Inv ∧ s82.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_18_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s82
    rcases Store.boolean_value_term h_a0 with ⟨hx_252, hbv_252⟩ | ⟨hx_252, hbv_252⟩ | ⟨hx_252, hbv_252⟩
    · ite_branch hbv_252
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v252, s83, hinv83, h_v252⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v253, s84, hinv84, h_v253⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 h_v252 dropping
      step as ⟨e_v254, he_v254⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v254 (by rw [he_v254]; rfl) h_v253 h_v4 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v254, s85, hinv85, h_v254⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 h_v252 dropping h_v253 he_v254 e_v254 v253
      step as ⟨e_v255, he_v255⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s85 e_v255 (by rw [he_v255]; rfl) h_v252 h_v254 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v255, s86, hinv86, h_v255⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 dropping h_v252 h_v254 he_v255 e_v255 v252 v254
      ite_done hinv86 hG with (eo_ite_true_rep _ hx_252 h_v255)
    · ite_branch hbv_252
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v256, s83, hinv83, h_v256⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 dropping
      step as ⟨e_v257, he_v257⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v257 (by rw [he_v257]; rfl) h_v256 h_v4 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v257, s84, hinv84, h_v257⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 dropping h_v256 he_v257 e_v257 v256
      ite_done hinv84 hG with (eo_ite_false_rep _ hx_252 h_v257)
    · ite_branch hbv_252
      ite_stuck hinv82 hG with hx_252)
  store_step with h_ite_v258 as ⟨v258, s83, hinv83, h_v258⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 dropping h_ite_v258 s82
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s83 0#u32 (0) (by rfl) hinv83 h64 as ⟨v259, s84, hinv84, h_v259⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 h_v251 h_v258 dropping hinv83 s83
  step as ⟨e_v260, he_v260⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s84 e_v260 (by rw [he_v260]; rfl) h_v251 h_v258 h_v259 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v260, s85, hinv85, h_v260⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 dropping h_v251 h_v258 h_v259 he_v260 hinv84 e_v260 s84 v258 v259
  store_step with Store.apply_mk_rep s85 v250 v260 _ _ hinv85 h64 h_v250 h_v260 as ⟨v261, s86, hinv86, h_v261⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 dropping h_v250 h_v260 hinv85 s85 v250 v260
  store_step with CtorSpec.eo__2d.constant s86 hinv86 h64 as ⟨v262, s87, hinv87, h_v262⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 dropping hinv86 s86
  store_step with CtorSpec.eo_str_2elen.constant s87 hinv87 h64 as ⟨v263, s88, hinv88, h_v263⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 dropping hinv87 s87
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s88 hinv88 h64 as ⟨v264, s89, hinv89, h_v264⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 dropping hinv88 s88
  have h_ite_v271 := (show if_19_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 v4 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_19_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s89
    rcases Store.boolean_value_term h_a0 with ⟨hx_265, hbv_265⟩ | ⟨hx_265, hbv_265⟩ | ⟨hx_265, hbv_265⟩
    · ite_branch hbv_265
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v265, s90, hinv90, h_v265⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v266, s91, hinv91, h_v266⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 h_v265 dropping
      step as ⟨e_v267, he_v267⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v267 (by rw [he_v267]; rfl) h_v266 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v267, s92, hinv92, h_v267⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 h_v265 dropping h_v266 he_v267 e_v267 v266
      step as ⟨e_v268, he_v268⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s92 e_v268 (by rw [he_v268]; rfl) h_v265 h_v267 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v268, s93, hinv93, h_v268⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 dropping h_v265 h_v267 he_v268 e_v268 v265 v267
      ite_done hinv93 hG with (eo_ite_true_rep _ hx_265 h_v268)
    · ite_branch hbv_265
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v269, s90, hinv90, h_v269⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 dropping
      step as ⟨e_v270, he_v270⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s90 e_v270 (by rw [he_v270]; rfl) h_v269 h_v4 hinv90 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v270, s91, hinv91, h_v270⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 dropping h_v269 he_v270 e_v270 v269
      ite_done hinv91 hG with (eo_ite_false_rep _ hx_265 h_v270)
    · ite_branch hbv_265
      ite_stuck hinv89 hG with hx_265)
  store_step with h_ite_v271 as ⟨v271, s90, hinv90, h_v271⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 dropping h_ite_v271 hinv89 s89
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by rfl) hinv90 h64 as ⟨v272, s91, hinv91, h_v272⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 h_v264 h_v271 dropping hinv90 s90
  step as ⟨e_v273, he_v273⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v273 (by rw [he_v273]; rfl) h_v264 h_v271 h_v272 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v273, s92, hinv92, h_v273⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 h_v263 dropping h_v264 h_v271 h_v272 he_v273 hinv91 e_v273 s91 v264 v271 v272
  store_step with Store.apply_mk_rep s92 v263 v273 _ _ hinv92 h64 h_v263 h_v273 as ⟨v274, s93, hinv93, h_v274⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v262 dropping h_v263 h_v273 hinv92 s92 v263 v273
  store_step with Store.apply_mk_rep s93 v262 v274 _ _ hinv93 h64 h_v262 h_v274 as ⟨v275, s94, hinv94, h_v275⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 dropping h_v262 h_v274 hinv93 s93 v262 v274
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s94 1#u32 (1) (by rfl) hinv94 h64 as ⟨v276, s95, hinv95, h_v276⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 dropping hinv94 s94
  have h_ite_v305 := (show if_22_eo__24eo_5fprog_5fconcat_5fcprop s95 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s95.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_22_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s95
    rcases Store.boolean_value_term h_a0 with ⟨hx_277, hbv_277⟩ | ⟨hx_277, hbv_277⟩ | ⟨hx_277, hbv_277⟩
    · ite_branch hbv_277
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s95 hinv95 h64 as ⟨v277, s96, hinv96, h_v277⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s96 hinv96 h64 as ⟨v278, s97, hinv97, h_v278⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v279, s98, hinv98, h_v279⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 dropping
      have h_ite_v286 := (show if_20_eo__24eo_5fprog_5fconcat_5fcprop s98 a0 v4 ⦃ r s' => s'.Inv ∧ s98.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_20_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s98
        rcases Store.boolean_value_term h_a0 with ⟨hx_280, hbv_280⟩ | ⟨hx_280, hbv_280⟩ | ⟨hx_280, hbv_280⟩
        · ite_branch hbv_280
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v280, s99, hinv99, h_v280⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s99 hinv99 h64 as ⟨v281, s100, hinv100, h_v281⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 h_v280 dropping
          step as ⟨e_v282, he_v282⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s100 e_v282 (by rw [he_v282]; rfl) h_v281 h_v4 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v282, s101, hinv101, h_v282⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 h_v280 dropping h_v281 he_v282 e_v282 v281
          step as ⟨e_v283, he_v283⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s101 e_v283 (by rw [he_v283]; rfl) h_v280 h_v282 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v283, s102, hinv102, h_v283⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 dropping h_v280 h_v282 he_v283 e_v283 v280 v282
          ite_done hinv102 hG with (eo_ite_true_rep _ hx_280 h_v283)
        · ite_branch hbv_280
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v284, s99, hinv99, h_v284⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 dropping
          step as ⟨e_v285, he_v285⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s99 e_v285 (by rw [he_v285]; rfl) h_v284 h_v4 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v285, s100, hinv100, h_v285⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 dropping h_v284 he_v285 e_v285 v284
          ite_done hinv100 hG with (eo_ite_false_rep _ hx_280 h_v285)
        · ite_branch hbv_280
          ite_stuck hinv98 hG with hx_280)
      store_step with h_ite_v286 as ⟨v286, s99, hinv99, h_v286⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 dropping h_ite_v286
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s99 0#u32 (0) (by rfl) hinv99 h64 as ⟨v287, s100, hinv100, h_v287⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 h_v279 h_v286 dropping
      step as ⟨e_v288, he_v288⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s100 e_v288 (by rw [he_v288]; rfl) h_v279 h_v286 h_v287 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v288, s101, hinv101, h_v288⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 h_v278 dropping h_v279 h_v286 h_v287 he_v288 e_v288 v279 v286 v287
      step as ⟨e_v289, he_v289⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s101 e_v289 (by rw [he_v289]; rfl) h_v278 h_v288 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v289, s102, hinv102, h_v289⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 dropping h_v278 h_v288 he_v289 e_v289 v278 v288
      store_step with ih.eo__24str_5fflatten s102 v289 _ hinv102 h64 (hG.rem hrem) h_v289 as ⟨v290, s103, hinv103, h_v290⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v277 dropping h_v289 v289
      step as ⟨e_v291, he_v291⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s103 e_v291 (by rw [he_v291]; rfl) h_v277 h_v290 hinv103 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v291, s104, hinv104, h_v291⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping h_v277 h_v290 he_v291 e_v291 v277 v290
      ite_done hinv104 hG with (eo_ite_true_rep _ hx_277 h_v291)
    · ite_branch hbv_277
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s95 hinv95 h64 as ⟨v292, s96, hinv96, h_v292⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s96 hinv96 h64 as ⟨v293, s97, hinv97, h_v293⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 dropping
      have h_ite_v300 := (show if_21_eo__24eo_5fprog_5fconcat_5fcprop s97 a0 v4 ⦃ r s' => s'.Inv ∧ s97.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_21_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s97
        rcases Store.boolean_value_term h_a0 with ⟨hx_294, hbv_294⟩ | ⟨hx_294, hbv_294⟩ | ⟨hx_294, hbv_294⟩
        · ite_branch hbv_294
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v294, s98, hinv98, h_v294⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v295, s99, hinv99, h_v295⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 h_v294 dropping
          step as ⟨e_v296, he_v296⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s99 e_v296 (by rw [he_v296]; rfl) h_v295 h_v4 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v296, s100, hinv100, h_v296⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 h_v294 dropping h_v295 he_v296 e_v296 v295
          step as ⟨e_v297, he_v297⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s100 e_v297 (by rw [he_v297]; rfl) h_v294 h_v296 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v297, s101, hinv101, h_v297⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 dropping h_v294 h_v296 he_v297 e_v297 v294 v296
          ite_done hinv101 hG with (eo_ite_true_rep _ hx_294 h_v297)
        · ite_branch hbv_294
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v298, s98, hinv98, h_v298⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 dropping
          step as ⟨e_v299, he_v299⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s98 e_v299 (by rw [he_v299]; rfl) h_v298 h_v4 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v299, s99, hinv99, h_v299⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 dropping h_v298 he_v299 e_v299 v298
          ite_done hinv99 hG with (eo_ite_false_rep _ hx_294 h_v299)
        · ite_branch hbv_294
          ite_stuck hinv97 hG with hx_294)
      store_step with h_ite_v300 as ⟨v300, s98, hinv98, h_v300⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 dropping h_ite_v300
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s98 0#u32 (0) (by rfl) hinv98 h64 as ⟨v301, s99, hinv99, h_v301⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 h_v293 h_v300 dropping
      step as ⟨e_v302, he_v302⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s99 e_v302 (by rw [he_v302]; rfl) h_v293 h_v300 h_v301 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v302, s100, hinv100, h_v302⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v292 dropping h_v293 h_v300 h_v301 he_v302 e_v302 v293 v300 v301
      step as ⟨e_v303, he_v303⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s100 e_v303 (by rw [he_v303]; rfl) h_v292 h_v302 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v303, s101, hinv101, h_v303⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping h_v292 h_v302 he_v303 e_v303 v292 v302
      store_step with ih.eo__24str_5fflatten s101 v303 _ hinv101 h64 (hG.rem hrem) h_v303 as ⟨v304, s102, hinv102, h_v304⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping h_v303 v303
      ite_done hinv102 hG with (eo_ite_false_rep _ hx_277 h_v304)
    · ite_branch hbv_277
      ite_stuck hinv95 hG with hx_277)
  store_step with h_ite_v305 as ⟨v305, s96, hinv96, h_v305⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping h_ite_v305 hinv95 s95
  store_step with ih.eo__24str_5ftail s96 v305 _ hinv96 h64 (hG.rem hrem) h_v305 as ⟨v306, s97, hinv97, h_v306⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping h_v305 hinv96 s96 v305
  have h_ite_v335 := (show if_25_eo__24eo_5fprog_5fconcat_5fcprop s97 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s97.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_25_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s97
    rcases Store.boolean_value_term h_a0 with ⟨hx_307, hbv_307⟩ | ⟨hx_307, hbv_307⟩ | ⟨hx_307, hbv_307⟩
    · ite_branch hbv_307
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v307, s98, hinv98, h_v307⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v308, s99, hinv99, h_v308⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s99 hinv99 h64 as ⟨v309, s100, hinv100, h_v309⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 dropping
      have h_ite_v316 := (show if_23_eo__24eo_5fprog_5fconcat_5fcprop s100 a0 v7 ⦃ r s' => s'.Inv ∧ s100.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_23_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s100
        rcases Store.boolean_value_term h_a0 with ⟨hx_310, hbv_310⟩ | ⟨hx_310, hbv_310⟩ | ⟨hx_310, hbv_310⟩
        · ite_branch hbv_310
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s100 hinv100 h64 as ⟨v310, s101, hinv101, h_v310⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s101 hinv101 h64 as ⟨v311, s102, hinv102, h_v311⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 h_v310 dropping
          step as ⟨e_v312, he_v312⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s102 e_v312 (by rw [he_v312]; rfl) h_v311 h_v7 hinv102 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v312, s103, hinv103, h_v312⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 h_v310 dropping h_v311 he_v312 e_v312 v311
          step as ⟨e_v313, he_v313⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s103 e_v313 (by rw [he_v313]; rfl) h_v310 h_v312 hinv103 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v313, s104, hinv104, h_v313⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 dropping h_v310 h_v312 he_v313 e_v313 v310 v312
          ite_done hinv104 hG with (eo_ite_true_rep _ hx_310 h_v313)
        · ite_branch hbv_310
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s100 hinv100 h64 as ⟨v314, s101, hinv101, h_v314⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 dropping
          step as ⟨e_v315, he_v315⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s101 e_v315 (by rw [he_v315]; rfl) h_v314 h_v7 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v315, s102, hinv102, h_v315⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 dropping h_v314 he_v315 e_v315 v314
          ite_done hinv102 hG with (eo_ite_false_rep _ hx_310 h_v315)
        · ite_branch hbv_310
          ite_stuck hinv100 hG with hx_310)
      store_step with h_ite_v316 as ⟨v316, s101, hinv101, h_v316⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 dropping h_ite_v316
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s101 1#u32 (1) (by rfl) hinv101 h64 as ⟨v317, s102, hinv102, h_v317⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 h_v309 h_v316 dropping
      step as ⟨e_v318, he_v318⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s102 e_v318 (by rw [he_v318]; rfl) h_v309 h_v316 h_v317 hinv102 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v318, s103, hinv103, h_v318⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 h_v308 dropping h_v309 h_v316 h_v317 he_v318 e_v318 v309 v316 v317
      step as ⟨e_v319, he_v319⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s103 e_v319 (by rw [he_v319]; rfl) h_v308 h_v318 hinv103 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v319, s104, hinv104, h_v319⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 dropping h_v308 h_v318 he_v319 e_v319 v308 v318
      store_step with ih.eo__24str_5fflatten s104 v319 _ hinv104 h64 (hG.rem hrem) h_v319 as ⟨v320, s105, hinv105, h_v320⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v307 dropping h_v319 v319
      step as ⟨e_v321, he_v321⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s105 e_v321 (by rw [he_v321]; rfl) h_v307 h_v320 hinv105 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v321, s106, hinv106, h_v321⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 dropping h_v307 h_v320 he_v321 e_v321 v307 v320
      ite_done hinv106 hG with (eo_ite_true_rep _ hx_307 h_v321)
    · ite_branch hbv_307
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v322, s98, hinv98, h_v322⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v323, s99, hinv99, h_v323⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 dropping
      have h_ite_v330 := (show if_24_eo__24eo_5fprog_5fconcat_5fcprop s99 a0 v7 ⦃ r s' => s'.Inv ∧ s99.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_24_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s99
        rcases Store.boolean_value_term h_a0 with ⟨hx_324, hbv_324⟩ | ⟨hx_324, hbv_324⟩ | ⟨hx_324, hbv_324⟩
        · ite_branch hbv_324
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s99 hinv99 h64 as ⟨v324, s100, hinv100, h_v324⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s100 hinv100 h64 as ⟨v325, s101, hinv101, h_v325⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 h_v324 dropping
          step as ⟨e_v326, he_v326⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s101 e_v326 (by rw [he_v326]; rfl) h_v325 h_v7 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v326, s102, hinv102, h_v326⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 h_v324 dropping h_v325 he_v326 e_v326 v325
          step as ⟨e_v327, he_v327⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s102 e_v327 (by rw [he_v327]; rfl) h_v324 h_v326 hinv102 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v327, s103, hinv103, h_v327⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 dropping h_v324 h_v326 he_v327 e_v327 v324 v326
          ite_done hinv103 hG with (eo_ite_true_rep _ hx_324 h_v327)
        · ite_branch hbv_324
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s99 hinv99 h64 as ⟨v328, s100, hinv100, h_v328⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 dropping
          step as ⟨e_v329, he_v329⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s100 e_v329 (by rw [he_v329]; rfl) h_v328 h_v7 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v329, s101, hinv101, h_v329⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 dropping h_v328 he_v329 e_v329 v328
          ite_done hinv101 hG with (eo_ite_false_rep _ hx_324 h_v329)
        · ite_branch hbv_324
          ite_stuck hinv99 hG with hx_324)
      store_step with h_ite_v330 as ⟨v330, s100, hinv100, h_v330⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 dropping h_ite_v330
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s100 1#u32 (1) (by rfl) hinv100 h64 as ⟨v331, s101, hinv101, h_v331⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 h_v323 h_v330 dropping
      step as ⟨e_v332, he_v332⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s101 e_v332 (by rw [he_v332]; rfl) h_v323 h_v330 h_v331 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v332, s102, hinv102, h_v332⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 h_v322 dropping h_v323 h_v330 h_v331 he_v332 e_v332 v323 v330 v331
      step as ⟨e_v333, he_v333⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s102 e_v333 (by rw [he_v333]; rfl) h_v322 h_v332 hinv102 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v333, s103, hinv103, h_v333⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 dropping h_v322 h_v332 he_v333 e_v333 v322 v332
      store_step with ih.eo__24str_5fflatten s103 v333 _ hinv103 h64 (hG.rem hrem) h_v333 as ⟨v334, s104, hinv104, h_v334⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 dropping h_v333 v333
      ite_done hinv104 hG with (eo_ite_false_rep _ hx_307 h_v334)
    · ite_branch hbv_307
      ite_stuck hinv97 hG with hx_307)
  store_step with h_ite_v335 as ⟨v335, s98, hinv98, h_v335⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 h_v306 dropping h_ite_v335 hinv97 s97
  store_step with ih.eo__24str_5foverlap_5frec s98 v306 v335 _ _ hinv98 h64 (hG.rem hrem) h_v306 h_v335 as ⟨v336, s99, hinv99, h_v336⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 h_v276 dropping h_v306 h_v335 hinv98 s98 v306 v335
  step as ⟨e_v337, he_v337⟩
  store_step with Store.builtin_spec_add s99 e_v337 (by rw [he_v337]; rfl) h_v276 h_v336 hinv99 h64 as ⟨v337, s100, hinv100, h_v337⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 h_v275 dropping h_v276 h_v336 he_v337 hinv99 e_v337 s99 v276 v336
  store_step with Store.apply_mk_rep s100 v275 v337 _ _ hinv100 h64 h_v275 h_v337 as ⟨v338, s101, hinv101, h_v338⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v261 dropping h_v275 h_v337 hinv100 s100 v275 v337
  store_step with Store.apply_mk_rep s101 v261 v338 _ _ hinv101 h64 h_v261 h_v338 as ⟨v339, s102, hinv102, h_v339⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 dropping h_v261 h_v338 hinv101 s101 v261 v338
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s102 1#u32 (1) (by rfl) hinv102 h64 as ⟨v340, s103, hinv103, h_v340⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 dropping hinv102 s102
  have h_ite_v369 := (show if_28_eo__24eo_5fprog_5fconcat_5fcprop s103 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s103.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_28_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s103
    rcases Store.boolean_value_term h_a0 with ⟨hx_341, hbv_341⟩ | ⟨hx_341, hbv_341⟩ | ⟨hx_341, hbv_341⟩
    · ite_branch hbv_341
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s103 hinv103 h64 as ⟨v341, s104, hinv104, h_v341⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s104 hinv104 h64 as ⟨v342, s105, hinv105, h_v342⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v343, s106, hinv106, h_v343⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 dropping
      have h_ite_v350 := (show if_26_eo__24eo_5fprog_5fconcat_5fcprop s106 a0 v4 ⦃ r s' => s'.Inv ∧ s106.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_26_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s106
        rcases Store.boolean_value_term h_a0 with ⟨hx_344, hbv_344⟩ | ⟨hx_344, hbv_344⟩ | ⟨hx_344, hbv_344⟩
        · ite_branch hbv_344
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v344, s107, hinv107, h_v344⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v345, s108, hinv108, h_v345⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 h_v344 dropping
          step as ⟨e_v346, he_v346⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v346 (by rw [he_v346]; rfl) h_v345 h_v4 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v346, s109, hinv109, h_v346⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 h_v344 dropping h_v345 he_v346 e_v346 v345
          step as ⟨e_v347, he_v347⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v347 (by rw [he_v347]; rfl) h_v344 h_v346 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v347, s110, hinv110, h_v347⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 dropping h_v344 h_v346 he_v347 e_v347 v344 v346
          ite_done hinv110 hG with (eo_ite_true_rep _ hx_344 h_v347)
        · ite_branch hbv_344
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v348, s107, hinv107, h_v348⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 dropping
          step as ⟨e_v349, he_v349⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v349 (by rw [he_v349]; rfl) h_v348 h_v4 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v349, s108, hinv108, h_v349⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 dropping h_v348 he_v349 e_v349 v348
          ite_done hinv108 hG with (eo_ite_false_rep _ hx_344 h_v349)
        · ite_branch hbv_344
          ite_stuck hinv106 hG with hx_344)
      store_step with h_ite_v350 as ⟨v350, s107, hinv107, h_v350⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 dropping h_ite_v350
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s107 0#u32 (0) (by rfl) hinv107 h64 as ⟨v351, s108, hinv108, h_v351⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 h_v343 h_v350 dropping
      step as ⟨e_v352, he_v352⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s108 e_v352 (by rw [he_v352]; rfl) h_v343 h_v350 h_v351 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v352, s109, hinv109, h_v352⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 h_v342 dropping h_v343 h_v350 h_v351 he_v352 e_v352 v343 v350 v351
      step as ⟨e_v353, he_v353⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s109 e_v353 (by rw [he_v353]; rfl) h_v342 h_v352 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v353, s110, hinv110, h_v353⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 dropping h_v342 h_v352 he_v353 e_v353 v342 v352
      store_step with ih.eo__24str_5fflatten s110 v353 _ hinv110 h64 (hG.rem hrem) h_v353 as ⟨v354, s111, hinv111, h_v354⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v341 dropping h_v353 v353
      step as ⟨e_v355, he_v355⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s111 e_v355 (by rw [he_v355]; rfl) h_v341 h_v354 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v355, s112, hinv112, h_v355⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping h_v341 h_v354 he_v355 e_v355 v341 v354
      ite_done hinv112 hG with (eo_ite_true_rep _ hx_341 h_v355)
    · ite_branch hbv_341
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s103 hinv103 h64 as ⟨v356, s104, hinv104, h_v356⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s104 hinv104 h64 as ⟨v357, s105, hinv105, h_v357⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 dropping
      have h_ite_v364 := (show if_27_eo__24eo_5fprog_5fconcat_5fcprop s105 a0 v4 ⦃ r s' => s'.Inv ∧ s105.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_27_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s105
        rcases Store.boolean_value_term h_a0 with ⟨hx_358, hbv_358⟩ | ⟨hx_358, hbv_358⟩ | ⟨hx_358, hbv_358⟩
        · ite_branch hbv_358
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v358, s106, hinv106, h_v358⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v359, s107, hinv107, h_v359⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 h_v358 dropping
          step as ⟨e_v360, he_v360⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v360 (by rw [he_v360]; rfl) h_v359 h_v4 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v360, s108, hinv108, h_v360⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 h_v358 dropping h_v359 he_v360 e_v360 v359
          step as ⟨e_v361, he_v361⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s108 e_v361 (by rw [he_v361]; rfl) h_v358 h_v360 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v361, s109, hinv109, h_v361⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 dropping h_v358 h_v360 he_v361 e_v361 v358 v360
          ite_done hinv109 hG with (eo_ite_true_rep _ hx_358 h_v361)
        · ite_branch hbv_358
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v362, s106, hinv106, h_v362⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 dropping
          step as ⟨e_v363, he_v363⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s106 e_v363 (by rw [he_v363]; rfl) h_v362 h_v4 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v363, s107, hinv107, h_v363⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 dropping h_v362 he_v363 e_v363 v362
          ite_done hinv107 hG with (eo_ite_false_rep _ hx_358 h_v363)
        · ite_branch hbv_358
          ite_stuck hinv105 hG with hx_358)
      store_step with h_ite_v364 as ⟨v364, s106, hinv106, h_v364⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 dropping h_ite_v364
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s106 0#u32 (0) (by rfl) hinv106 h64 as ⟨v365, s107, hinv107, h_v365⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 h_v357 h_v364 dropping
      step as ⟨e_v366, he_v366⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s107 e_v366 (by rw [he_v366]; rfl) h_v357 h_v364 h_v365 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v366, s108, hinv108, h_v366⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v356 dropping h_v357 h_v364 h_v365 he_v366 e_v366 v357 v364 v365
      step as ⟨e_v367, he_v367⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v367 (by rw [he_v367]; rfl) h_v356 h_v366 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v367, s109, hinv109, h_v367⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping h_v356 h_v366 he_v367 e_v367 v356 v366
      store_step with ih.eo__24str_5fflatten s109 v367 _ hinv109 h64 (hG.rem hrem) h_v367 as ⟨v368, s110, hinv110, h_v368⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping h_v367 v367
      ite_done hinv110 hG with (eo_ite_false_rep _ hx_341 h_v368)
    · ite_branch hbv_341
      ite_stuck hinv103 hG with hx_341)
  store_step with h_ite_v369 as ⟨v369, s104, hinv104, h_v369⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping h_ite_v369 hinv103 s103
  store_step with ih.eo__24str_5ftail s104 v369 _ hinv104 h64 (hG.rem hrem) h_v369 as ⟨v370, s105, hinv105, h_v370⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 dropping h_v369 hinv104 s104 v369
  have h_ite_v399 := (show if_31_eo__24eo_5fprog_5fconcat_5fcprop s105 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s105.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_31_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s105
    rcases Store.boolean_value_term h_a0 with ⟨hx_371, hbv_371⟩ | ⟨hx_371, hbv_371⟩ | ⟨hx_371, hbv_371⟩
    · ite_branch hbv_371
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v371, s106, hinv106, h_v371⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v372, s107, hinv107, h_v372⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v373, s108, hinv108, h_v373⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 dropping
      have h_ite_v380 := (show if_29_eo__24eo_5fprog_5fconcat_5fcprop s108 a0 v7 ⦃ r s' => s'.Inv ∧ s108.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_29_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s108
        rcases Store.boolean_value_term h_a0 with ⟨hx_374, hbv_374⟩ | ⟨hx_374, hbv_374⟩ | ⟨hx_374, hbv_374⟩
        · ite_branch hbv_374
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v374, s109, hinv109, h_v374⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s109 hinv109 h64 as ⟨v375, s110, hinv110, h_v375⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 h_v374 dropping
          step as ⟨e_v376, he_v376⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s110 e_v376 (by rw [he_v376]; rfl) h_v375 h_v7 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v376, s111, hinv111, h_v376⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 h_v374 dropping h_v375 he_v376 e_v376 v375
          step as ⟨e_v377, he_v377⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s111 e_v377 (by rw [he_v377]; rfl) h_v374 h_v376 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v377, s112, hinv112, h_v377⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 dropping h_v374 h_v376 he_v377 e_v377 v374 v376
          ite_done hinv112 hG with (eo_ite_true_rep _ hx_374 h_v377)
        · ite_branch hbv_374
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v378, s109, hinv109, h_v378⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 dropping
          step as ⟨e_v379, he_v379⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s109 e_v379 (by rw [he_v379]; rfl) h_v378 h_v7 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v379, s110, hinv110, h_v379⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 dropping h_v378 he_v379 e_v379 v378
          ite_done hinv110 hG with (eo_ite_false_rep _ hx_374 h_v379)
        · ite_branch hbv_374
          ite_stuck hinv108 hG with hx_374)
      store_step with h_ite_v380 as ⟨v380, s109, hinv109, h_v380⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 dropping h_ite_v380
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s109 1#u32 (1) (by rfl) hinv109 h64 as ⟨v381, s110, hinv110, h_v381⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 h_v373 h_v380 dropping
      step as ⟨e_v382, he_v382⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s110 e_v382 (by rw [he_v382]; rfl) h_v373 h_v380 h_v381 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v382, s111, hinv111, h_v382⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 h_v372 dropping h_v373 h_v380 h_v381 he_v382 e_v382 v373 v380 v381
      step as ⟨e_v383, he_v383⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s111 e_v383 (by rw [he_v383]; rfl) h_v372 h_v382 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v383, s112, hinv112, h_v383⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 dropping h_v372 h_v382 he_v383 e_v383 v372 v382
      store_step with ih.eo__24str_5fflatten s112 v383 _ hinv112 h64 (hG.rem hrem) h_v383 as ⟨v384, s113, hinv113, h_v384⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v371 dropping h_v383 v383
      step as ⟨e_v385, he_v385⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s113 e_v385 (by rw [he_v385]; rfl) h_v371 h_v384 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v385, s114, hinv114, h_v385⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 dropping h_v371 h_v384 he_v385 hinv113 e_v385 s113 v371 v384
      ite_done hinv114 hG with (eo_ite_true_rep _ hx_371 h_v385)
    · ite_branch hbv_371
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v386, s106, hinv106, h_v386⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v387, s107, hinv107, h_v387⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 dropping
      have h_ite_v394 := (show if_30_eo__24eo_5fprog_5fconcat_5fcprop s107 a0 v7 ⦃ r s' => s'.Inv ∧ s107.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_30_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s107
        rcases Store.boolean_value_term h_a0 with ⟨hx_388, hbv_388⟩ | ⟨hx_388, hbv_388⟩ | ⟨hx_388, hbv_388⟩
        · ite_branch hbv_388
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v388, s108, hinv108, h_v388⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v389, s109, hinv109, h_v389⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 h_v388 dropping
          step as ⟨e_v390, he_v390⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s109 e_v390 (by rw [he_v390]; rfl) h_v389 h_v7 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v390, s110, hinv110, h_v390⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 h_v388 dropping h_v389 he_v390 e_v390 v389
          step as ⟨e_v391, he_v391⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s110 e_v391 (by rw [he_v391]; rfl) h_v388 h_v390 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v391, s111, hinv111, h_v391⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 dropping h_v388 h_v390 he_v391 e_v391 v388 v390
          ite_done hinv111 hG with (eo_ite_true_rep _ hx_388 h_v391)
        · ite_branch hbv_388
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v392, s108, hinv108, h_v392⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 dropping
          step as ⟨e_v393, he_v393⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v393 (by rw [he_v393]; rfl) h_v392 h_v7 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v393, s109, hinv109, h_v393⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 dropping h_v392 he_v393 e_v393 v392
          ite_done hinv109 hG with (eo_ite_false_rep _ hx_388 h_v393)
        · ite_branch hbv_388
          ite_stuck hinv107 hG with hx_388)
      store_step with h_ite_v394 as ⟨v394, s108, hinv108, h_v394⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 dropping h_ite_v394 hinv107 s107
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s108 1#u32 (1) (by rfl) hinv108 h64 as ⟨v395, s109, hinv109, h_v395⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 h_v387 h_v394 dropping hinv108 s108
      step as ⟨e_v396, he_v396⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s109 e_v396 (by rw [he_v396]; rfl) h_v387 h_v394 h_v395 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v396, s110, hinv110, h_v396⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 h_v386 dropping h_v387 h_v394 h_v395 he_v396 hinv109 e_v396 s109 v387 v394 v395
      step as ⟨e_v397, he_v397⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s110 e_v397 (by rw [he_v397]; rfl) h_v386 h_v396 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v397, s111, hinv111, h_v397⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 dropping h_v386 h_v396 he_v397 hinv110 e_v397 s110 v386 v396
      store_step with ih.eo__24str_5fflatten s111 v397 _ hinv111 h64 (hG.rem hrem) h_v397 as ⟨v398, s112, hinv112, h_v398⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 dropping h_v397 hinv111 s111 v397
      ite_done hinv112 hG with (eo_ite_false_rep _ hx_371 h_v398)
    · ite_branch hbv_371
      ite_stuck hinv105 hG with hx_371)
  store_step with h_ite_v399 as ⟨v399, s106, hinv106, h_v399⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v339 h_v340 h_v370 dropping h_ite_v399 hinv105 s105
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_85 n ih s106 v370 v399 v340 v339 v249 v24 a0 v4 v7 v248 hinv106 h64 (hG.rem hrem) h_v370 h_v399 h_v340 h_v339 h_v249 h_v24 h_a0 h_v4 h_v7 h_v248 (by ns_tac) hn_v24 hn_a0 hn_v4 hn_v7 unfolding more_85_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v575, s158, hinv158, h_v575⟩ growing hG
  tail_done hinv158 hG with h_v575

set_option maxHeartbeats 4080000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_81 (n : Nat) (ih : Specs n) (s58 : Store) (v103 v115 a0 v4 v7 v102 v90 v89 v85 v81 v80 v24 : Term) {x_v115 x_a0 x_v4 x_v7 x_v102 x_v89 x_v85 x_v24 : Eo.Term}
    (hinv58 : s58.Inv) (h64 : Platform64) (hrem : s58.remaining ≤ n) (h_v103 : Represents.rep s58 v103 (Eo.Term.UOp Eo.UserOp.neg)) (h_v115 : Represents.rep s58 v115 x_v115) (h_a0 : Represents.rep s58 a0 x_a0) (h_v4 : Represents.rep s58 v4 x_v4) (h_v7 : Represents.rep s58 v7 x_v7) (h_v102 : Represents.rep s58 v102 x_v102) (h_v90 : Represents.rep s58 v90 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v89 : Represents.rep s58 v89 x_v89) (h_v85 : Represents.rep s58 v85 x_v85) (h_v81 : Represents.rep s58 v81 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v80 : Represents.rep s58 v80 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v24 : Represents.rep s58 v24 x_v24) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v89 : x_v89 ≠ Eo.Term.Stuck) (hn_v85 : x_v85 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) :
    more_81_eo__24eo_5fprog_5fconcat_5fcprop s58 v103 v115 a0 v4 v7 v102 v90 v89 v85 v81 v80 v24 ⦃ r s' => s'.Inv ∧ s58.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply x_v85 (Eo.__eo_mk_apply x_v89 (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply x_v102 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) x_v115) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_81_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s58
  store_step with Store.apply_mk_rep s58 v103 v115 _ _ hinv58 h64 h_v103 h_v115 as ⟨v116, s59, hinv59, h_v116⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 dropping h_v103 h_v115 hinv58 s58 v103 v115
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s59 1#u32 (1) (by rfl) hinv59 h64 as ⟨v117, s60, hinv60, h_v117⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 dropping hinv59 s59
  have h_ite_v146 := (show if_8_eo__24eo_5fprog_5fconcat_5fcprop s60 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s60.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_8_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s60
    rcases Store.boolean_value_term h_a0 with ⟨hx_118, hbv_118⟩ | ⟨hx_118, hbv_118⟩ | ⟨hx_118, hbv_118⟩
    · ite_branch hbv_118
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s60 hinv60 h64 as ⟨v118, s61, hinv61, h_v118⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s61 hinv61 h64 as ⟨v119, s62, hinv62, h_v119⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v120, s63, hinv63, h_v120⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 dropping
      have h_ite_v127 := (show if_6_eo__24eo_5fprog_5fconcat_5fcprop s63 a0 v4 ⦃ r s' => s'.Inv ∧ s63.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_6_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s63
        rcases Store.boolean_value_term h_a0 with ⟨hx_121, hbv_121⟩ | ⟨hx_121, hbv_121⟩ | ⟨hx_121, hbv_121⟩
        · ite_branch hbv_121
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v121, s64, hinv64, h_v121⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v122, s65, hinv65, h_v122⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 h_v121 dropping
          step as ⟨e_v123, he_v123⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v123 (by rw [he_v123]; rfl) h_v122 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v123, s66, hinv66, h_v123⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 h_v121 dropping h_v122 he_v123 e_v123 v122
          step as ⟨e_v124, he_v124⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s66 e_v124 (by rw [he_v124]; rfl) h_v121 h_v123 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v124, s67, hinv67, h_v124⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 dropping h_v121 h_v123 he_v124 e_v124 v121 v123
          ite_done hinv67 hG with (eo_ite_true_rep _ hx_121 h_v124)
        · ite_branch hbv_121
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v125, s64, hinv64, h_v125⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 dropping
          step as ⟨e_v126, he_v126⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s64 e_v126 (by rw [he_v126]; rfl) h_v125 h_v4 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v126, s65, hinv65, h_v126⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 dropping h_v125 he_v126 e_v126 v125
          ite_done hinv65 hG with (eo_ite_false_rep _ hx_121 h_v126)
        · ite_branch hbv_121
          ite_stuck hinv63 hG with hx_121)
      store_step with h_ite_v127 as ⟨v127, s64, hinv64, h_v127⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 dropping h_ite_v127
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s64 0#u32 (0) (by rfl) hinv64 h64 as ⟨v128, s65, hinv65, h_v128⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 h_v120 h_v127 dropping
      step as ⟨e_v129, he_v129⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s65 e_v129 (by rw [he_v129]; rfl) h_v120 h_v127 h_v128 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v129, s66, hinv66, h_v129⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 h_v119 dropping h_v120 h_v127 h_v128 he_v129 e_v129 v120 v127 v128
      step as ⟨e_v130, he_v130⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v130 (by rw [he_v130]; rfl) h_v119 h_v129 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v130, s67, hinv67, h_v130⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 dropping h_v119 h_v129 he_v130 e_v130 v119 v129
      store_step with ih.eo__24str_5fflatten s67 v130 _ hinv67 h64 (hG.rem hrem) h_v130 as ⟨v131, s68, hinv68, h_v131⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v118 dropping h_v130 v130
      step as ⟨e_v132, he_v132⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v132 (by rw [he_v132]; rfl) h_v118 h_v131 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v132, s69, hinv69, h_v132⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping h_v118 h_v131 he_v132 e_v132 v118 v131
      ite_done hinv69 hG with (eo_ite_true_rep _ hx_118 h_v132)
    · ite_branch hbv_118
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s60 hinv60 h64 as ⟨v133, s61, hinv61, h_v133⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s61 hinv61 h64 as ⟨v134, s62, hinv62, h_v134⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 dropping
      have h_ite_v141 := (show if_7_eo__24eo_5fprog_5fconcat_5fcprop s62 a0 v4 ⦃ r s' => s'.Inv ∧ s62.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_7_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s62
        rcases Store.boolean_value_term h_a0 with ⟨hx_135, hbv_135⟩ | ⟨hx_135, hbv_135⟩ | ⟨hx_135, hbv_135⟩
        · ite_branch hbv_135
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v135, s63, hinv63, h_v135⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v136, s64, hinv64, h_v136⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 h_v135 dropping
          step as ⟨e_v137, he_v137⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s64 e_v137 (by rw [he_v137]; rfl) h_v136 h_v4 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v137, s65, hinv65, h_v137⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 h_v135 dropping h_v136 he_v137 e_v137 v136
          step as ⟨e_v138, he_v138⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s65 e_v138 (by rw [he_v138]; rfl) h_v135 h_v137 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v138, s66, hinv66, h_v138⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 dropping h_v135 h_v137 he_v138 e_v138 v135 v137
          ite_done hinv66 hG with (eo_ite_true_rep _ hx_135 h_v138)
        · ite_branch hbv_135
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v139, s63, hinv63, h_v139⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 dropping
          step as ⟨e_v140, he_v140⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s63 e_v140 (by rw [he_v140]; rfl) h_v139 h_v4 hinv63 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v140, s64, hinv64, h_v140⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 dropping h_v139 he_v140 e_v140 v139
          ite_done hinv64 hG with (eo_ite_false_rep _ hx_135 h_v140)
        · ite_branch hbv_135
          ite_stuck hinv62 hG with hx_135)
      store_step with h_ite_v141 as ⟨v141, s63, hinv63, h_v141⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 dropping h_ite_v141
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s63 0#u32 (0) (by rfl) hinv63 h64 as ⟨v142, s64, hinv64, h_v142⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 h_v134 h_v141 dropping
      step as ⟨e_v143, he_v143⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s64 e_v143 (by rw [he_v143]; rfl) h_v134 h_v141 h_v142 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v143, s65, hinv65, h_v143⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v133 dropping h_v134 h_v141 h_v142 he_v143 e_v143 v134 v141 v142
      step as ⟨e_v144, he_v144⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v144 (by rw [he_v144]; rfl) h_v133 h_v143 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v144, s66, hinv66, h_v144⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping h_v133 h_v143 he_v144 e_v144 v133 v143
      store_step with ih.eo__24str_5fflatten s66 v144 _ hinv66 h64 (hG.rem hrem) h_v144 as ⟨v145, s67, hinv67, h_v145⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping h_v144 v144
      ite_done hinv67 hG with (eo_ite_false_rep _ hx_118 h_v145)
    · ite_branch hbv_118
      ite_stuck hinv60 hG with hx_118)
  store_step with h_ite_v146 as ⟨v146, s61, hinv61, h_v146⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping h_ite_v146 hinv60 s60
  store_step with ih.eo__24str_5ftail s61 v146 _ hinv61 h64 (hG.rem hrem) h_v146 as ⟨v147, s62, hinv62, h_v147⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping h_v146 hinv61 s61 v146
  have h_ite_v176 := (show if_11_eo__24eo_5fprog_5fconcat_5fcprop s62 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s62.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_11_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s62
    rcases Store.boolean_value_term h_a0 with ⟨hx_148, hbv_148⟩ | ⟨hx_148, hbv_148⟩ | ⟨hx_148, hbv_148⟩
    · ite_branch hbv_148
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v148, s63, hinv63, h_v148⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v149, s64, hinv64, h_v149⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v150, s65, hinv65, h_v150⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 dropping
      have h_ite_v157 := (show if_9_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v7 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_9_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s65
        rcases Store.boolean_value_term h_a0 with ⟨hx_151, hbv_151⟩ | ⟨hx_151, hbv_151⟩ | ⟨hx_151, hbv_151⟩
        · ite_branch hbv_151
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v151, s66, hinv66, h_v151⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v152, s67, hinv67, h_v152⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 h_v151 dropping
          step as ⟨e_v153, he_v153⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v153 (by rw [he_v153]; rfl) h_v152 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v153, s68, hinv68, h_v153⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 h_v151 dropping h_v152 he_v153 e_v153 v152
          step as ⟨e_v154, he_v154⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v154 (by rw [he_v154]; rfl) h_v151 h_v153 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v154, s69, hinv69, h_v154⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 dropping h_v151 h_v153 he_v154 e_v154 v151 v153
          ite_done hinv69 hG with (eo_ite_true_rep _ hx_151 h_v154)
        · ite_branch hbv_151
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v155, s66, hinv66, h_v155⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 dropping
          step as ⟨e_v156, he_v156⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v156 (by rw [he_v156]; rfl) h_v155 h_v7 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v156, s67, hinv67, h_v156⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 dropping h_v155 he_v156 e_v156 v155
          ite_done hinv67 hG with (eo_ite_false_rep _ hx_151 h_v156)
        · ite_branch hbv_151
          ite_stuck hinv65 hG with hx_151)
      store_step with h_ite_v157 as ⟨v157, s66, hinv66, h_v157⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 dropping h_ite_v157
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s66 1#u32 (1) (by rfl) hinv66 h64 as ⟨v158, s67, hinv67, h_v158⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 h_v150 h_v157 dropping
      step as ⟨e_v159, he_v159⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v159 (by rw [he_v159]; rfl) h_v150 h_v157 h_v158 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v159, s68, hinv68, h_v159⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 h_v149 dropping h_v150 h_v157 h_v158 he_v159 e_v159 v150 v157 v158
      step as ⟨e_v160, he_v160⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v160 (by rw [he_v160]; rfl) h_v149 h_v159 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v160, s69, hinv69, h_v160⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 dropping h_v149 h_v159 he_v160 e_v160 v149 v159
      store_step with ih.eo__24str_5fflatten s69 v160 _ hinv69 h64 (hG.rem hrem) h_v160 as ⟨v161, s70, hinv70, h_v161⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v148 dropping h_v160 v160
      step as ⟨e_v162, he_v162⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s70 e_v162 (by rw [he_v162]; rfl) h_v148 h_v161 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v162, s71, hinv71, h_v162⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 dropping h_v148 h_v161 he_v162 e_v162 v148 v161
      ite_done hinv71 hG with (eo_ite_true_rep _ hx_148 h_v162)
    · ite_branch hbv_148
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v163, s63, hinv63, h_v163⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v164, s64, hinv64, h_v164⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 dropping
      have h_ite_v171 := (show if_10_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v7 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_10_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s64
        rcases Store.boolean_value_term h_a0 with ⟨hx_165, hbv_165⟩ | ⟨hx_165, hbv_165⟩ | ⟨hx_165, hbv_165⟩
        · ite_branch hbv_165
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v165, s65, hinv65, h_v165⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v166, s66, hinv66, h_v166⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 h_v165 dropping
          step as ⟨e_v167, he_v167⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v167 (by rw [he_v167]; rfl) h_v166 h_v7 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v167, s67, hinv67, h_v167⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 h_v165 dropping h_v166 he_v167 e_v167 v166
          step as ⟨e_v168, he_v168⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v168 (by rw [he_v168]; rfl) h_v165 h_v167 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v168, s68, hinv68, h_v168⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 dropping h_v165 h_v167 he_v168 e_v168 v165 v167
          ite_done hinv68 hG with (eo_ite_true_rep _ hx_165 h_v168)
        · ite_branch hbv_165
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v169, s65, hinv65, h_v169⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 dropping
          step as ⟨e_v170, he_v170⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v170 (by rw [he_v170]; rfl) h_v169 h_v7 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v170, s66, hinv66, h_v170⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 dropping h_v169 he_v170 e_v170 v169
          ite_done hinv66 hG with (eo_ite_false_rep _ hx_165 h_v170)
        · ite_branch hbv_165
          ite_stuck hinv64 hG with hx_165)
      store_step with h_ite_v171 as ⟨v171, s65, hinv65, h_v171⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 dropping h_ite_v171
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s65 1#u32 (1) (by rfl) hinv65 h64 as ⟨v172, s66, hinv66, h_v172⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 h_v164 h_v171 dropping
      step as ⟨e_v173, he_v173⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v173 (by rw [he_v173]; rfl) h_v164 h_v171 h_v172 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v173, s67, hinv67, h_v173⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 h_v163 dropping h_v164 h_v171 h_v172 he_v173 e_v173 v164 v171 v172
      step as ⟨e_v174, he_v174⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v174 (by rw [he_v174]; rfl) h_v163 h_v173 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v174, s68, hinv68, h_v174⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 dropping h_v163 h_v173 he_v174 e_v174 v163 v173
      store_step with ih.eo__24str_5fflatten s68 v174 _ hinv68 h64 (hG.rem hrem) h_v174 as ⟨v175, s69, hinv69, h_v175⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 dropping h_v174 v174
      ite_done hinv69 hG with (eo_ite_false_rep _ hx_148 h_v175)
    · ite_branch hbv_148
      ite_stuck hinv62 hG with hx_148)
  store_step with h_ite_v176 as ⟨v176, s63, hinv63, h_v176⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 h_v147 dropping h_ite_v176 hinv62 s62
  store_step with ih.eo__24str_5foverlap_5frec s63 v147 v176 _ _ hinv63 h64 (hG.rem hrem) h_v147 h_v176 as ⟨v177, s64, hinv64, h_v177⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 h_v117 dropping h_v147 h_v176 hinv63 s63 v147 v176
  step as ⟨e_v178, he_v178⟩
  store_step with Store.builtin_spec_add s64 e_v178 (by rw [he_v178]; rfl) h_v117 h_v177 hinv64 h64 as ⟨v178, s65, hinv65, h_v178⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v116 dropping h_v117 h_v177 he_v178 hinv64 e_v178 s64 v117 v177
  store_step with Store.apply_mk_rep s65 v116 v178 _ _ hinv65 h64 h_v116 h_v178 as ⟨v179, s66, hinv66, h_v179⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 dropping h_v116 h_v178 hinv65 s65 v116 v178
  store_step with Store.apply_mk_rep s66 v102 v179 _ _ hinv66 h64 h_v102 h_v179 as ⟨v180, s67, hinv67, h_v180⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 dropping h_v102 h_v179 hinv66 s66 v102 v179
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by rfl) hinv67 h64 as ⟨v181, s68, hinv68, h_v181⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 dropping hinv67 s67
  have h_ite_v210 := (show if_14_eo__24eo_5fprog_5fconcat_5fcprop s68 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s68.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_14_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s68
    rcases Store.boolean_value_term h_a0 with ⟨hx_182, hbv_182⟩ | ⟨hx_182, hbv_182⟩ | ⟨hx_182, hbv_182⟩
    · ite_branch hbv_182
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v182, s69, hinv69, h_v182⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v183, s70, hinv70, h_v183⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v184, s71, hinv71, h_v184⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 dropping
      have h_ite_v191 := (show if_12_eo__24eo_5fprog_5fconcat_5fcprop s71 a0 v4 ⦃ r s' => s'.Inv ∧ s71.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_12_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s71
        rcases Store.boolean_value_term h_a0 with ⟨hx_185, hbv_185⟩ | ⟨hx_185, hbv_185⟩ | ⟨hx_185, hbv_185⟩
        · ite_branch hbv_185
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v185, s72, hinv72, h_v185⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v186, s73, hinv73, h_v186⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 h_v185 dropping
          step as ⟨e_v187, he_v187⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v187 (by rw [he_v187]; rfl) h_v186 h_v4 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v187, s74, hinv74, h_v187⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 h_v185 dropping h_v186 he_v187 e_v187 v186
          step as ⟨e_v188, he_v188⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s74 e_v188 (by rw [he_v188]; rfl) h_v185 h_v187 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v188, s75, hinv75, h_v188⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 dropping h_v185 h_v187 he_v188 e_v188 v185 v187
          ite_done hinv75 hG with (eo_ite_true_rep _ hx_185 h_v188)
        · ite_branch hbv_185
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v189, s72, hinv72, h_v189⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 dropping
          step as ⟨e_v190, he_v190⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v190 (by rw [he_v190]; rfl) h_v189 h_v4 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v190, s73, hinv73, h_v190⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 dropping h_v189 he_v190 e_v190 v189
          ite_done hinv73 hG with (eo_ite_false_rep _ hx_185 h_v190)
        · ite_branch hbv_185
          ite_stuck hinv71 hG with hx_185)
      store_step with h_ite_v191 as ⟨v191, s72, hinv72, h_v191⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 dropping h_ite_v191
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s72 0#u32 (0) (by rfl) hinv72 h64 as ⟨v192, s73, hinv73, h_v192⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 h_v184 h_v191 dropping
      step as ⟨e_v193, he_v193⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s73 e_v193 (by rw [he_v193]; rfl) h_v184 h_v191 h_v192 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v193, s74, hinv74, h_v193⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 h_v183 dropping h_v184 h_v191 h_v192 he_v193 e_v193 v184 v191 v192
      step as ⟨e_v194, he_v194⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v194 (by rw [he_v194]; rfl) h_v183 h_v193 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v194, s75, hinv75, h_v194⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 dropping h_v183 h_v193 he_v194 e_v194 v183 v193
      store_step with ih.eo__24str_5fflatten s75 v194 _ hinv75 h64 (hG.rem hrem) h_v194 as ⟨v195, s76, hinv76, h_v195⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v182 dropping h_v194 v194
      step as ⟨e_v196, he_v196⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v196 (by rw [he_v196]; rfl) h_v182 h_v195 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v196, s77, hinv77, h_v196⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping h_v182 h_v195 he_v196 e_v196 v182 v195
      ite_done hinv77 hG with (eo_ite_true_rep _ hx_182 h_v196)
    · ite_branch hbv_182
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v197, s69, hinv69, h_v197⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v198, s70, hinv70, h_v198⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 dropping
      have h_ite_v205 := (show if_13_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_13_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s70
        rcases Store.boolean_value_term h_a0 with ⟨hx_199, hbv_199⟩ | ⟨hx_199, hbv_199⟩ | ⟨hx_199, hbv_199⟩
        · ite_branch hbv_199
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v199, s71, hinv71, h_v199⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v200, s72, hinv72, h_v200⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 h_v199 dropping
          step as ⟨e_v201, he_v201⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v201 (by rw [he_v201]; rfl) h_v200 h_v4 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v201, s73, hinv73, h_v201⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 h_v199 dropping h_v200 he_v201 e_v201 v200
          step as ⟨e_v202, he_v202⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v202 (by rw [he_v202]; rfl) h_v199 h_v201 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v202, s74, hinv74, h_v202⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 dropping h_v199 h_v201 he_v202 e_v202 v199 v201
          ite_done hinv74 hG with (eo_ite_true_rep _ hx_199 h_v202)
        · ite_branch hbv_199
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v203, s71, hinv71, h_v203⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 dropping
          step as ⟨e_v204, he_v204⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v204 (by rw [he_v204]; rfl) h_v203 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v204, s72, hinv72, h_v204⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 dropping h_v203 he_v204 e_v204 v203
          ite_done hinv72 hG with (eo_ite_false_rep _ hx_199 h_v204)
        · ite_branch hbv_199
          ite_stuck hinv70 hG with hx_199)
      store_step with h_ite_v205 as ⟨v205, s71, hinv71, h_v205⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 dropping h_ite_v205
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by rfl) hinv71 h64 as ⟨v206, s72, hinv72, h_v206⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 h_v198 h_v205 dropping
      step as ⟨e_v207, he_v207⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v207 (by rw [he_v207]; rfl) h_v198 h_v205 h_v206 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v207, s73, hinv73, h_v207⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v197 dropping h_v198 h_v205 h_v206 he_v207 e_v207 v198 v205 v206
      step as ⟨e_v208, he_v208⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v208 (by rw [he_v208]; rfl) h_v197 h_v207 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v208, s74, hinv74, h_v208⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping h_v197 h_v207 he_v208 e_v208 v197 v207
      store_step with ih.eo__24str_5fflatten s74 v208 _ hinv74 h64 (hG.rem hrem) h_v208 as ⟨v209, s75, hinv75, h_v209⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping h_v208 v208
      ite_done hinv75 hG with (eo_ite_false_rep _ hx_182 h_v209)
    · ite_branch hbv_182
      ite_stuck hinv68 hG with hx_182)
  store_step with h_ite_v210 as ⟨v210, s69, hinv69, h_v210⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping h_ite_v210 hinv68 s68
  store_step with ih.eo__24str_5ftail s69 v210 _ hinv69 h64 (hG.rem hrem) h_v210 as ⟨v211, s70, hinv70, h_v211⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping h_v210 hinv69 s69 v210
  have h_ite_v240 := (show if_17_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_17_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s70
    rcases Store.boolean_value_term h_a0 with ⟨hx_212, hbv_212⟩ | ⟨hx_212, hbv_212⟩ | ⟨hx_212, hbv_212⟩
    · ite_branch hbv_212
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v212, s71, hinv71, h_v212⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v213, s72, hinv72, h_v213⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v214, s73, hinv73, h_v214⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 dropping
      have h_ite_v221 := (show if_15_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v7 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_15_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s73
        rcases Store.boolean_value_term h_a0 with ⟨hx_215, hbv_215⟩ | ⟨hx_215, hbv_215⟩ | ⟨hx_215, hbv_215⟩
        · ite_branch hbv_215
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v215, s74, hinv74, h_v215⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v216, s75, hinv75, h_v216⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 h_v215 dropping
          step as ⟨e_v217, he_v217⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v217 (by rw [he_v217]; rfl) h_v216 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v217, s76, hinv76, h_v217⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 h_v215 dropping h_v216 he_v217 e_v217 v216
          step as ⟨e_v218, he_v218⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v218 (by rw [he_v218]; rfl) h_v215 h_v217 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v218, s77, hinv77, h_v218⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 dropping h_v215 h_v217 he_v218 e_v218 v215 v217
          ite_done hinv77 hG with (eo_ite_true_rep _ hx_215 h_v218)
        · ite_branch hbv_215
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v219, s74, hinv74, h_v219⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 dropping
          step as ⟨e_v220, he_v220⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v220 (by rw [he_v220]; rfl) h_v219 h_v7 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v220, s75, hinv75, h_v220⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 dropping h_v219 he_v220 e_v220 v219
          ite_done hinv75 hG with (eo_ite_false_rep _ hx_215 h_v220)
        · ite_branch hbv_215
          ite_stuck hinv73 hG with hx_215)
      store_step with h_ite_v221 as ⟨v221, s74, hinv74, h_v221⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 dropping h_ite_v221
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s74 1#u32 (1) (by rfl) hinv74 h64 as ⟨v222, s75, hinv75, h_v222⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 h_v214 h_v221 dropping
      step as ⟨e_v223, he_v223⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v223 (by rw [he_v223]; rfl) h_v214 h_v221 h_v222 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v223, s76, hinv76, h_v223⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 h_v213 dropping h_v214 h_v221 h_v222 he_v223 e_v223 v214 v221 v222
      step as ⟨e_v224, he_v224⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v224 (by rw [he_v224]; rfl) h_v213 h_v223 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v224, s77, hinv77, h_v224⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 dropping h_v213 h_v223 he_v224 e_v224 v213 v223
      store_step with ih.eo__24str_5fflatten s77 v224 _ hinv77 h64 (hG.rem hrem) h_v224 as ⟨v225, s78, hinv78, h_v225⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v212 dropping h_v224 v224
      step as ⟨e_v226, he_v226⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s78 e_v226 (by rw [he_v226]; rfl) h_v212 h_v225 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v226, s79, hinv79, h_v226⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 dropping h_v212 h_v225 he_v226 e_v226 v212 v225
      ite_done hinv79 hG with (eo_ite_true_rep _ hx_212 h_v226)
    · ite_branch hbv_212
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v227, s71, hinv71, h_v227⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v228, s72, hinv72, h_v228⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 dropping
      have h_ite_v235 := (show if_16_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 v7 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_16_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s72
        rcases Store.boolean_value_term h_a0 with ⟨hx_229, hbv_229⟩ | ⟨hx_229, hbv_229⟩ | ⟨hx_229, hbv_229⟩
        · ite_branch hbv_229
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v229, s73, hinv73, h_v229⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v230, s74, hinv74, h_v230⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 h_v229 dropping
          step as ⟨e_v231, he_v231⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v231 (by rw [he_v231]; rfl) h_v230 h_v7 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v231, s75, hinv75, h_v231⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 h_v229 dropping h_v230 he_v231 e_v231 v230
          step as ⟨e_v232, he_v232⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v232 (by rw [he_v232]; rfl) h_v229 h_v231 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v232, s76, hinv76, h_v232⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 dropping h_v229 h_v231 he_v232 e_v232 v229 v231
          ite_done hinv76 hG with (eo_ite_true_rep _ hx_229 h_v232)
        · ite_branch hbv_229
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v233, s73, hinv73, h_v233⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 dropping
          step as ⟨e_v234, he_v234⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v234 (by rw [he_v234]; rfl) h_v233 h_v7 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v234, s74, hinv74, h_v234⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 dropping h_v233 he_v234 e_v234 v233
          ite_done hinv74 hG with (eo_ite_false_rep _ hx_229 h_v234)
        · ite_branch hbv_229
          ite_stuck hinv72 hG with hx_229)
      store_step with h_ite_v235 as ⟨v235, s73, hinv73, h_v235⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 dropping h_ite_v235
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s73 1#u32 (1) (by rfl) hinv73 h64 as ⟨v236, s74, hinv74, h_v236⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 h_v228 h_v235 dropping
      step as ⟨e_v237, he_v237⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s74 e_v237 (by rw [he_v237]; rfl) h_v228 h_v235 h_v236 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v237, s75, hinv75, h_v237⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 h_v227 dropping h_v228 h_v235 h_v236 he_v237 e_v237 v228 v235 v236
      step as ⟨e_v238, he_v238⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v238 (by rw [he_v238]; rfl) h_v227 h_v237 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v238, s76, hinv76, h_v238⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 dropping h_v227 h_v237 he_v238 e_v238 v227 v237
      store_step with ih.eo__24str_5fflatten s76 v238 _ hinv76 h64 (hG.rem hrem) h_v238 as ⟨v239, s77, hinv77, h_v239⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 dropping h_v238 v238
      ite_done hinv77 hG with (eo_ite_false_rep _ hx_212 h_v239)
    · ite_branch hbv_212
      ite_stuck hinv70 hG with hx_212)
  store_step with h_ite_v240 as ⟨v240, s71, hinv71, h_v240⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 h_v211 dropping h_ite_v240 hinv70 s70
  store_step with ih.eo__24str_5foverlap_5frec s71 v211 v240 _ _ hinv71 h64 (hG.rem hrem) h_v211 h_v240 as ⟨v241, s72, hinv72, h_v241⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 h_v181 dropping h_v211 h_v240 hinv71 s71 v211 v240
  step as ⟨e_v242, he_v242⟩
  store_step with Store.builtin_spec_add s72 e_v242 (by rw [he_v242]; rfl) h_v181 h_v241 hinv72 h64 as ⟨v242, s73, hinv73, h_v242⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 h_v180 dropping h_v181 h_v241 he_v242 hinv72 e_v242 s72 v181 v241
  store_step with Store.apply_mk_rep s73 v180 v242 _ _ hinv73 h64 h_v180 h_v242 as ⟨v243, s74, hinv74, h_v243⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 h_v90 dropping h_v180 h_v242 hinv73 s73 v180 v242
  store_step with Store.apply_mk_rep s74 v90 v243 _ _ hinv74 h64 h_v90 h_v243 as ⟨v244, s75, hinv75, h_v244⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 h_v89 dropping h_v243 h_v90 hinv74 s74 v243 v90
  store_step with Store.apply_mk_rep s75 v89 v244 _ _ hinv75 h64 h_v89 h_v244 as ⟨v245, s76, hinv76, h_v245⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 h_v85 dropping h_v244 h_v89 hinv75 s75 v244 v89
  store_step with Store.apply_mk_rep s76 v85 v245 _ _ hinv76 h64 h_v85 h_v245 as ⟨v246, s77, hinv77, h_v246⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 h_v81 dropping h_v245 h_v85 hinv76 s76 v245 v85
  store_step with Store.apply_mk_rep s77 v81 v246 _ _ hinv77 h64 h_v81 h_v246 as ⟨v247, s78, hinv78, h_v247⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v80 dropping h_v246 h_v81 hinv77 s77 v246 v81
  store_step with Store.apply_mk_rep s78 v80 v247 _ _ hinv78 h64 h_v80 h_v247 as ⟨v248, s79, hinv79, h_v248⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v247 h_v80 hinv78 s78 v247 v80
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v249, s80, hinv80, h_v249⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 dropping hinv79 s79
  store_step with CtorSpec.eo_str_2esubstr.constant s80 hinv80 h64 as ⟨v250, s81, hinv81, h_v250⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 dropping hinv80 s80
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v251, s82, hinv82, h_v251⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v248 h_v249 h_v250 dropping hinv81 s81
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_83 n ih s82 a0 v4 v251 v250 v7 v249 v24 v248 hinv82 h64 (hG.rem hrem) h_a0 h_v4 h_v251 h_v250 h_v7 h_v249 h_v24 h_v248 hn_a0 hn_v4 hn_v7 hn_v24 unfolding more_83_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v575, s158, hinv158, h_v575⟩ growing hG
  tail_done hinv158 hG with h_v575

set_option maxHeartbeats 2580000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_78 (n : Nat) (ih : Specs n) (s94 : Store) (v742 v821 v738 v656 v655 a0 v4 v7 v654 : Term) {x_v742 x_v821 x_v738 x_a0 x_v4 x_v7 x_v654 : Eo.Term}
    (hinv94 : s94.Inv) (h64 : Platform64) (hrem : s94.remaining ≤ n) (h_v742 : Represents.rep s94 v742 x_v742) (h_v821 : Represents.rep s94 v821 x_v821) (h_v738 : Represents.rep s94 v738 x_v738) (h_v656 : Represents.rep s94 v656 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v655 : Represents.rep s94 v655 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_a0 : Represents.rep s94 a0 x_a0) (h_v4 : Represents.rep s94 v4 x_v4) (h_v7 : Represents.rep s94 v7 x_v7) (h_v654 : Represents.rep s94 v654 x_v654) (hn_v742 : x_v742 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    more_78_eo__24eo_5fprog_5fconcat_5fcprop s94 v742 v821 v738 v656 v655 a0 v4 v7 v654 ⦃ r s' => s'.Inv ∧ s94.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v654 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply x_v738 (Eo.__eo_mk_apply x_v742 x_v821)))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_78_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s94
  store_step with Store.apply_mk_rep s94 v742 v821 _ _ hinv94 h64 h_v742 h_v821 as ⟨v822, s95, hinv95, h_v822⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 dropping h_v742 h_v821 hinv94 s94 v742 v821
  store_step with Store.apply_mk_rep s95 v738 v822 _ _ hinv95 h64 h_v738 h_v822 as ⟨v823, s96, hinv96, h_v823⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 dropping h_v738 h_v822 hinv95 s95 v738 v822
  store_step with Store.apply_mk_rep s96 v656 v823 _ _ hinv96 h64 h_v656 h_v823 as ⟨v824, s97, hinv97, h_v824⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 dropping h_v656 h_v823 hinv96 s96 v656 v823
  store_step with Store.apply_mk_rep s97 v655 v824 _ _ hinv97 h64 h_v655 h_v824 as ⟨v825, s98, hinv98, h_v825⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 dropping h_v655 h_v824 hinv97 s97 v655 v824
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v826, s99, hinv99, h_v826⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 dropping hinv98 s98
  store_step with CtorSpec.eo_str_2esubstr.constant s99 hinv99 h64 as ⟨v827, s100, hinv100, h_v827⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 dropping hinv99 s99
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s100 hinv100 h64 as ⟨v828, s101, hinv101, h_v828⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 dropping hinv100 s100
  have h_ite_v835 := (show if_67_eo__24eo_5fprog_5fconcat_5fcprop s101 a0 v4 ⦃ r s' => s'.Inv ∧ s101.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_67_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s101
    rcases Store.boolean_value_term h_a0 with ⟨hx_829, hbv_829⟩ | ⟨hx_829, hbv_829⟩ | ⟨hx_829, hbv_829⟩
    · ite_branch hbv_829
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s101 hinv101 h64 as ⟨v829, s102, hinv102, h_v829⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s102 hinv102 h64 as ⟨v830, s103, hinv103, h_v830⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 h_v829 dropping
      step as ⟨e_v831, he_v831⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s103 e_v831 (by rw [he_v831]; rfl) h_v830 h_v4 hinv103 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v831, s104, hinv104, h_v831⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 h_v829 dropping h_v830 he_v831 e_v831 v830
      step as ⟨e_v832, he_v832⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s104 e_v832 (by rw [he_v832]; rfl) h_v829 h_v831 hinv104 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v832, s105, hinv105, h_v832⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 dropping h_v829 h_v831 he_v832 e_v832 v829 v831
      ite_done hinv105 hG with (eo_ite_true_rep _ hx_829 h_v832)
    · ite_branch hbv_829
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s101 hinv101 h64 as ⟨v833, s102, hinv102, h_v833⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 dropping
      step as ⟨e_v834, he_v834⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s102 e_v834 (by rw [he_v834]; rfl) h_v833 h_v4 hinv102 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v834, s103, hinv103, h_v834⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 dropping h_v833 he_v834 e_v834 v833
      ite_done hinv103 hG with (eo_ite_false_rep _ hx_829 h_v834)
    · ite_branch hbv_829
      ite_stuck hinv101 hG with hx_829)
  store_step with h_ite_v835 as ⟨v835, s102, hinv102, h_v835⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 dropping h_ite_v835 hinv101 s101
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s102 0#u32 (0) (by rfl) hinv102 h64 as ⟨v836, s103, hinv103, h_v836⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 h_v828 h_v835 dropping hinv102 s102
  step as ⟨e_v837, he_v837⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s103 e_v837 (by rw [he_v837]; rfl) h_v828 h_v835 h_v836 hinv103 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v837, s104, hinv104, h_v837⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v827 dropping h_v828 h_v835 h_v836 he_v837 hinv103 e_v837 s103 v828 v835 v836
  store_step with Store.apply_mk_rep s104 v827 v837 _ _ hinv104 h64 h_v827 h_v837 as ⟨v838, s105, hinv105, h_v838⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 dropping h_v827 h_v837 hinv104 s104 v827 v837
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s105 0#u32 (0) (by rfl) hinv105 h64 as ⟨v839, s106, hinv106, h_v839⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v838 dropping hinv105 s105
  store_step with Store.apply_mk_rep s106 v838 v839 _ _ hinv106 h64 h_v838 h_v839 as ⟨v840, s107, hinv107, h_v840⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 dropping h_v838 h_v839 hinv106 s106 v838 v839
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s107 1#u32 (1) (by rfl) hinv107 h64 as ⟨v841, s108, hinv108, h_v841⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 dropping hinv107 s107
  have h_ite_v870 := (show if_70_eo__24eo_5fprog_5fconcat_5fcprop s108 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s108.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_70_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s108
    rcases Store.boolean_value_term h_a0 with ⟨hx_842, hbv_842⟩ | ⟨hx_842, hbv_842⟩ | ⟨hx_842, hbv_842⟩
    · ite_branch hbv_842
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v842, s109, hinv109, h_v842⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s109 hinv109 h64 as ⟨v843, s110, hinv110, h_v843⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v844, s111, hinv111, h_v844⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 dropping
      have h_ite_v851 := (show if_68_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_68_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s111
        rcases Store.boolean_value_term h_a0 with ⟨hx_845, hbv_845⟩ | ⟨hx_845, hbv_845⟩ | ⟨hx_845, hbv_845⟩
        · ite_branch hbv_845
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v845, s112, hinv112, h_v845⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v846, s113, hinv113, h_v846⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 h_v845 dropping
          step as ⟨e_v847, he_v847⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v847 (by rw [he_v847]; rfl) h_v846 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v847, s114, hinv114, h_v847⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 h_v845 dropping h_v846 he_v847 e_v847 v846
          step as ⟨e_v848, he_v848⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v848 (by rw [he_v848]; rfl) h_v845 h_v847 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v848, s115, hinv115, h_v848⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 dropping h_v845 h_v847 he_v848 e_v848 v845 v847
          ite_done hinv115 hG with (eo_ite_true_rep _ hx_845 h_v848)
        · ite_branch hbv_845
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v849, s112, hinv112, h_v849⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 dropping
          step as ⟨e_v850, he_v850⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v850 (by rw [he_v850]; rfl) h_v849 h_v4 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v850, s113, hinv113, h_v850⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 dropping h_v849 he_v850 e_v850 v849
          ite_done hinv113 hG with (eo_ite_false_rep _ hx_845 h_v850)
        · ite_branch hbv_845
          ite_stuck hinv111 hG with hx_845)
      store_step with h_ite_v851 as ⟨v851, s112, hinv112, h_v851⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 dropping h_ite_v851
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s112 0#u32 (0) (by rfl) hinv112 h64 as ⟨v852, s113, hinv113, h_v852⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 h_v844 h_v851 dropping
      step as ⟨e_v853, he_v853⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s113 e_v853 (by rw [he_v853]; rfl) h_v844 h_v851 h_v852 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v853, s114, hinv114, h_v853⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 h_v843 dropping h_v844 h_v851 h_v852 he_v853 e_v853 v844 v851 v852
      step as ⟨e_v854, he_v854⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v854 (by rw [he_v854]; rfl) h_v843 h_v853 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v854, s115, hinv115, h_v854⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 dropping h_v843 h_v853 he_v854 e_v854 v843 v853
      store_step with ih.eo__24str_5fflatten s115 v854 _ hinv115 h64 (hG.rem hrem) h_v854 as ⟨v855, s116, hinv116, h_v855⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v842 dropping h_v854 v854
      step as ⟨e_v856, he_v856⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s116 e_v856 (by rw [he_v856]; rfl) h_v842 h_v855 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v856, s117, hinv117, h_v856⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping h_v842 h_v855 he_v856 e_v856 v842 v855
      ite_done hinv117 hG with (eo_ite_true_rep _ hx_842 h_v856)
    · ite_branch hbv_842
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v857, s109, hinv109, h_v857⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s109 hinv109 h64 as ⟨v858, s110, hinv110, h_v858⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 dropping
      have h_ite_v865 := (show if_69_eo__24eo_5fprog_5fconcat_5fcprop s110 a0 v4 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_69_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s110
        rcases Store.boolean_value_term h_a0 with ⟨hx_859, hbv_859⟩ | ⟨hx_859, hbv_859⟩ | ⟨hx_859, hbv_859⟩
        · ite_branch hbv_859
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v859, s111, hinv111, h_v859⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v860, s112, hinv112, h_v860⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 h_v859 dropping
          step as ⟨e_v861, he_v861⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v861 (by rw [he_v861]; rfl) h_v860 h_v4 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v861, s113, hinv113, h_v861⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 h_v859 dropping h_v860 he_v861 e_v861 v860
          step as ⟨e_v862, he_v862⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s113 e_v862 (by rw [he_v862]; rfl) h_v859 h_v861 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v862, s114, hinv114, h_v862⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 dropping h_v859 h_v861 he_v862 e_v862 v859 v861
          ite_done hinv114 hG with (eo_ite_true_rep _ hx_859 h_v862)
        · ite_branch hbv_859
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v863, s111, hinv111, h_v863⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 dropping
          step as ⟨e_v864, he_v864⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s111 e_v864 (by rw [he_v864]; rfl) h_v863 h_v4 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v864, s112, hinv112, h_v864⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 dropping h_v4 h_v863 he_v864 e_v864 v4 v863
          ite_done hinv112 hG with (eo_ite_false_rep _ hx_859 h_v864)
        · ite_branch hbv_859
          ite_stuck hinv110 hG with hx_859)
      store_step with h_ite_v865 as ⟨v865, s111, hinv111, h_v865⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 dropping h_ite_v865 v4
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s111 0#u32 (0) (by rfl) hinv111 h64 as ⟨v866, s112, hinv112, h_v866⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 h_v858 h_v865 dropping
      step as ⟨e_v867, he_v867⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s112 e_v867 (by rw [he_v867]; rfl) h_v858 h_v865 h_v866 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v867, s113, hinv113, h_v867⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v857 dropping h_v858 h_v865 h_v866 he_v867 e_v867 v858 v865 v866
      step as ⟨e_v868, he_v868⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v868 (by rw [he_v868]; rfl) h_v857 h_v867 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v868, s114, hinv114, h_v868⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping h_v857 h_v867 he_v868 e_v868 v857 v867
      store_step with ih.eo__24str_5fflatten s114 v868 _ hinv114 h64 (hG.rem hrem) h_v868 as ⟨v869, s115, hinv115, h_v869⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping h_v868 v868
      ite_done hinv115 hG with (eo_ite_false_rep _ hx_842 h_v869)
    · ite_branch hbv_842
      ite_stuck hinv108 hG with hx_842)
  store_step with h_ite_v870 as ⟨v870, s109, hinv109, h_v870⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping h_ite_v870 hinv108 s108 v4
  store_step with ih.eo__24str_5ftail s109 v870 _ hinv109 h64 (hG.rem hrem) h_v870 as ⟨v871, s110, hinv110, h_v871⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 dropping h_v870 hinv109 s109 v870
  have h_ite_v900 := (show if_73_eo__24eo_5fprog_5fconcat_5fcprop s110 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_73_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s110
    rcases Store.boolean_value_term h_a0 with ⟨hx_872, hbv_872⟩ | ⟨hx_872, hbv_872⟩ | ⟨hx_872, hbv_872⟩
    · ite_branch hbv_872
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v872, s111, hinv111, h_v872⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v873, s112, hinv112, h_v873⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v874, s113, hinv113, h_v874⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 dropping
      have h_ite_v881 := (show if_71_eo__24eo_5fprog_5fconcat_5fcprop s113 a0 v7 ⦃ r s' => s'.Inv ∧ s113.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_71_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s113
        rcases Store.boolean_value_term h_a0 with ⟨hx_875, hbv_875⟩ | ⟨hx_875, hbv_875⟩ | ⟨hx_875, hbv_875⟩
        · ite_branch hbv_875
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v875, s114, hinv114, h_v875⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s114 hinv114 h64 as ⟨v876, s115, hinv115, h_v876⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 h_v875 dropping
          step as ⟨e_v877, he_v877⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s115 e_v877 (by rw [he_v877]; rfl) h_v876 h_v7 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v877, s116, hinv116, h_v877⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 h_v875 dropping h_v876 he_v877 e_v877 v876
          step as ⟨e_v878, he_v878⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s116 e_v878 (by rw [he_v878]; rfl) h_v875 h_v877 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v878, s117, hinv117, h_v878⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 dropping h_v875 h_v877 he_v878 e_v878 v875 v877
          ite_done hinv117 hG with (eo_ite_true_rep _ hx_875 h_v878)
        · ite_branch hbv_875
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v879, s114, hinv114, h_v879⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 dropping
          step as ⟨e_v880, he_v880⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v880 (by rw [he_v880]; rfl) h_v879 h_v7 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v880, s115, hinv115, h_v880⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 dropping h_v879 he_v880 e_v880 v879
          ite_done hinv115 hG with (eo_ite_false_rep _ hx_875 h_v880)
        · ite_branch hbv_875
          ite_stuck hinv113 hG with hx_875)
      store_step with h_ite_v881 as ⟨v881, s114, hinv114, h_v881⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 dropping h_ite_v881
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s114 1#u32 (1) (by rfl) hinv114 h64 as ⟨v882, s115, hinv115, h_v882⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 h_v874 h_v881 dropping
      step as ⟨e_v883, he_v883⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s115 e_v883 (by rw [he_v883]; rfl) h_v874 h_v881 h_v882 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v883, s116, hinv116, h_v883⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 h_v873 dropping h_v874 h_v881 h_v882 he_v883 e_v883 v874 v881 v882
      step as ⟨e_v884, he_v884⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s116 e_v884 (by rw [he_v884]; rfl) h_v873 h_v883 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v884, s117, hinv117, h_v884⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 dropping h_v873 h_v883 he_v884 e_v884 v873 v883
      store_step with ih.eo__24str_5fflatten s117 v884 _ hinv117 h64 (hG.rem hrem) h_v884 as ⟨v885, s118, hinv118, h_v885⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v872 dropping h_v884 v884
      step as ⟨e_v886, he_v886⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s118 e_v886 (by rw [he_v886]; rfl) h_v872 h_v885 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v886, s119, hinv119, h_v886⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 dropping h_v872 h_v885 he_v886 e_v886 v872 v885
      ite_done hinv119 hG with (eo_ite_true_rep _ hx_872 h_v886)
    · ite_branch hbv_872
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v887, s111, hinv111, h_v887⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v888, s112, hinv112, h_v888⟩ growing hG carrying h_a0 h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 dropping
      have h_ite_v895 := (show if_72_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v7 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_72_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s112
        rcases Store.boolean_value_term h_a0 with ⟨hx_889, hbv_889⟩ | ⟨hx_889, hbv_889⟩ | ⟨hx_889, hbv_889⟩
        · ite_branch hbv_889
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v889, s113, hinv113, h_v889⟩ growing hG carrying h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 dropping h_a0
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v890, s114, hinv114, h_v890⟩ growing hG carrying h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 h_v889 dropping
          step as ⟨e_v891, he_v891⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v891 (by rw [he_v891]; rfl) h_v890 h_v7 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v891, s115, hinv115, h_v891⟩ growing hG carrying h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 h_v889 dropping h_v890 he_v891 e_v891 v890
          step as ⟨e_v892, he_v892⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v892 (by rw [he_v892]; rfl) h_v889 h_v891 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v892, s116, hinv116, h_v892⟩ growing hG carrying h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 dropping h_v889 h_v891 he_v892 e_v892 v889 v891
          ite_done hinv116 hG with (eo_ite_true_rep _ hx_889 h_v892)
        · ite_branch hbv_889
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v893, s113, hinv113, h_v893⟩ growing hG carrying h_v7 h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 dropping h_a0
          step as ⟨e_v894, he_v894⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v894 (by rw [he_v894]; rfl) h_v893 h_v7 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v894, s114, hinv114, h_v894⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 dropping h_v7 h_v893 he_v894 e_v894 v7 v893
          ite_done hinv114 hG with (eo_ite_false_rep _ hx_889 h_v894)
        · ite_branch hbv_889
          ite_stuck hinv112 hG with hx_889)
      store_step with h_ite_v895 as ⟨v895, s113, hinv113, h_v895⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 dropping h_a0 h_ite_v895 v7
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by rfl) hinv113 h64 as ⟨v896, s114, hinv114, h_v896⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 h_v888 h_v895 dropping
      step as ⟨e_v897, he_v897⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v897 (by rw [he_v897]; rfl) h_v888 h_v895 h_v896 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v897, s115, hinv115, h_v897⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 h_v887 dropping h_v888 h_v895 h_v896 he_v897 e_v897 v888 v895 v896
      step as ⟨e_v898, he_v898⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s115 e_v898 (by rw [he_v898]; rfl) h_v887 h_v897 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v898, s116, hinv116, h_v898⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 dropping h_v887 h_v897 he_v898 e_v898 v887 v897
      store_step with ih.eo__24str_5fflatten s116 v898 _ hinv116 h64 (hG.rem hrem) h_v898 as ⟨v899, s117, hinv117, h_v899⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 dropping h_v898 v898
      ite_done hinv117 hG with (eo_ite_false_rep _ hx_872 h_v899)
    · ite_branch hbv_872
      ite_stuck hinv110 hG with hx_872)
  store_step with h_ite_v900 as ⟨v900, s111, hinv111, h_v900⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 h_v871 dropping h_ite_v900 hinv110 s110 v7
  store_step with ih.eo__24str_5foverlap_5frec s111 v871 v900 _ _ hinv111 h64 (hG.rem hrem) h_v871 h_v900 as ⟨v901, s112, hinv112, h_v901⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 h_v841 dropping h_v871 h_v900 hinv111 s111 v871 v900
  step as ⟨e_v902, he_v902⟩
  store_step with Store.builtin_spec_add s112 e_v902 (by rw [he_v902]; rfl) h_v841 h_v901 hinv112 h64 as ⟨v902, s113, hinv113, h_v902⟩ growing hG carrying h_v654 h_v825 h_v826 h_v840 dropping h_v841 h_v901 he_v902 hinv112 e_v902 s112 v841 v901
  store_step with Store.apply_mk_rep s113 v840 v902 _ _ hinv113 h64 h_v840 h_v902 as ⟨v903, s114, hinv114, h_v903⟩ growing hG carrying h_v654 h_v825 h_v826 dropping h_v840 h_v902 hinv113 s113 v840 v902
  store_step with ih.eo__24eo_5ftypeof s114 v903 _ hinv114 h64 (hG.rem hrem) h_v903 as ⟨v904, s115, hinv115, h_v904⟩ growing hG carrying h_v654 h_v825 h_v826 dropping h_v903 hinv114 s114 v903
  store_step with ih.eo__24eo_5fnil s115 v826 v904 _ _ hinv115 h64 (hG.rem hrem) h_v826 h_v904 as ⟨v905, s116, hinv116, h_v905⟩ growing hG carrying h_v654 h_v825 dropping h_v826 h_v904 hinv115 s115 v826 v904
  store_step with Store.apply_mk_rep s116 v825 v905 _ _ hinv116 h64 h_v825 h_v905 as ⟨v906, s117, hinv117, h_v906⟩ growing hG carrying h_v654 dropping h_v825 h_v905 hinv116 s116 v825 v905
  store_step with Store.apply_mk_rep s117 v654 v906 _ _ hinv117 h64 h_v654 h_v906 as ⟨v907, s118, hinv118, h_v907⟩ growing hG carrying dropping h_v654 h_v906 hinv117 s117 v654 v906
  tail_done hinv118 hG with h_v907

set_option maxHeartbeats 2580000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_76 (n : Nat) (ih : Specs n) (s70 : Store) (v673 v735 v659 v658 v24 a0 v4 v7 v656 v655 v654 : Term) {x_v673 x_v735 x_v658 x_v24 x_a0 x_v4 x_v7 x_v654 : Eo.Term}
    (hinv70 : s70.Inv) (h64 : Platform64) (hrem : s70.remaining ≤ n) (h_v673 : Represents.rep s70 v673 x_v673) (h_v735 : Represents.rep s70 v735 x_v735) (h_v659 : Represents.rep s70 v659 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v658 : Represents.rep s70 v658 x_v658) (h_v24 : Represents.rep s70 v24 x_v24) (h_a0 : Represents.rep s70 a0 x_a0) (h_v4 : Represents.rep s70 v4 x_v4) (h_v7 : Represents.rep s70 v7 x_v7) (h_v656 : Represents.rep s70 v656 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v655 : Represents.rep s70 v655 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v654 : Represents.rep s70 v654 x_v654) (hn_v658 : x_v658 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    more_76_eo__24eo_5fprog_5fconcat_5fcprop s70 v673 v735 v659 v658 v24 a0 v4 v7 v656 v655 v654 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v654 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.__eo_mk_apply x_v658 (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply x_v673 x_v735))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_76_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s70
  store_step with Store.apply_mk_rep s70 v673 v735 _ _ hinv70 h64 h_v673 h_v735 as ⟨v736, s71, hinv71, h_v736⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 dropping h_v673 h_v735 hinv70 s70 v673 v735
  store_step with Store.apply_mk_rep s71 v659 v736 _ _ hinv71 h64 h_v659 h_v736 as ⟨v737, s72, hinv72, h_v737⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 dropping h_v659 h_v736 hinv71 s71 v659 v736
  store_step with Store.apply_mk_rep s72 v658 v737 _ _ hinv72 h64 h_v658 h_v737 as ⟨v738, s73, hinv73, h_v738⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 dropping h_v658 h_v737 hinv72 s72 v658 v737
  store_step with CtorSpec.eo__2d.constant s73 hinv73 h64 as ⟨v739, s74, hinv74, h_v739⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v738 dropping hinv73 s73
  store_step with CtorSpec.eo_str_2elen.constant s74 hinv74 h64 as ⟨v740, s75, hinv75, h_v740⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v738 h_v739 dropping hinv74 s74
  store_step with Store.apply_rep s75 v740 v24 _ _ hinv75 h64 h_v740 h_v24 (by ns_tac) (by ns_tac) as ⟨v741, s76, hinv76, h_v741⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v739 dropping h_v24 h_v740 hinv75 s75 v24 v740
  store_step with Store.apply_rep s76 v739 v741 _ _ hinv76 h64 h_v739 h_v741 (by ns_tac) (by ns_tac) as ⟨v742, s77, hinv77, h_v742⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 dropping h_v739 h_v741 hinv76 s76 v739 v741
  store_step with CtorSpec.eo_str_2elen.constant s77 hinv77 h64 as ⟨v743, s78, hinv78, h_v743⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 dropping hinv77 s77
  store_step with CtorSpec.eo_str_2esubstr.constant s78 hinv78 h64 as ⟨v744, s79, hinv79, h_v744⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 dropping hinv78 s78
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v745, s80, hinv80, h_v745⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 dropping hinv79 s79
  have h_ite_v752 := (show if_60_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v4 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_60_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s80
    rcases Store.boolean_value_term h_a0 with ⟨hx_746, hbv_746⟩ | ⟨hx_746, hbv_746⟩ | ⟨hx_746, hbv_746⟩
    · ite_branch hbv_746
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v746, s81, hinv81, h_v746⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v747, s82, hinv82, h_v747⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 h_v746 dropping
      step as ⟨e_v748, he_v748⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v748 (by rw [he_v748]; rfl) h_v747 h_v4 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v748, s83, hinv83, h_v748⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 h_v746 dropping h_v747 he_v748 e_v748 v747
      step as ⟨e_v749, he_v749⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v749 (by rw [he_v749]; rfl) h_v746 h_v748 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v749, s84, hinv84, h_v749⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 dropping h_v746 h_v748 he_v749 e_v749 v746 v748
      ite_done hinv84 hG with (eo_ite_true_rep _ hx_746 h_v749)
    · ite_branch hbv_746
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v750, s81, hinv81, h_v750⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 dropping
      step as ⟨e_v751, he_v751⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v751 (by rw [he_v751]; rfl) h_v750 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v751, s82, hinv82, h_v751⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 dropping h_v750 he_v751 e_v751 v750
      ite_done hinv82 hG with (eo_ite_false_rep _ hx_746 h_v751)
    · ite_branch hbv_746
      ite_stuck hinv80 hG with hx_746)
  store_step with h_ite_v752 as ⟨v752, s81, hinv81, h_v752⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 dropping h_ite_v752 hinv80 s80
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s81 0#u32 (0) (by rfl) hinv81 h64 as ⟨v753, s82, hinv82, h_v753⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 h_v745 h_v752 dropping hinv81 s81
  step as ⟨e_v754, he_v754⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v754 (by rw [he_v754]; rfl) h_v745 h_v752 h_v753 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v754, s83, hinv83, h_v754⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v744 dropping h_v745 h_v752 h_v753 he_v754 hinv82 e_v754 s82 v745 v752 v753
  store_step with Store.apply_mk_rep s83 v744 v754 _ _ hinv83 h64 h_v744 h_v754 as ⟨v755, s84, hinv84, h_v755⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 dropping h_v744 h_v754 hinv83 s83 v744 v754
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s84 0#u32 (0) (by rfl) hinv84 h64 as ⟨v756, s85, hinv85, h_v756⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v755 dropping hinv84 s84
  store_step with Store.apply_mk_rep s85 v755 v756 _ _ hinv85 h64 h_v755 h_v756 as ⟨v757, s86, hinv86, h_v757⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 dropping h_v755 h_v756 hinv85 s85 v755 v756
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s86 1#u32 (1) (by rfl) hinv86 h64 as ⟨v758, s87, hinv87, h_v758⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 dropping hinv86 s86
  have h_ite_v787 := (show if_63_eo__24eo_5fprog_5fconcat_5fcprop s87 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s87.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_63_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s87
    rcases Store.boolean_value_term h_a0 with ⟨hx_759, hbv_759⟩ | ⟨hx_759, hbv_759⟩ | ⟨hx_759, hbv_759⟩
    · ite_branch hbv_759
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s87 hinv87 h64 as ⟨v759, s88, hinv88, h_v759⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s88 hinv88 h64 as ⟨v760, s89, hinv89, h_v760⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v761, s90, hinv90, h_v761⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 dropping
      have h_ite_v768 := (show if_61_eo__24eo_5fprog_5fconcat_5fcprop s90 a0 v4 ⦃ r s' => s'.Inv ∧ s90.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_61_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s90
        rcases Store.boolean_value_term h_a0 with ⟨hx_762, hbv_762⟩ | ⟨hx_762, hbv_762⟩ | ⟨hx_762, hbv_762⟩
        · ite_branch hbv_762
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v762, s91, hinv91, h_v762⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s91 hinv91 h64 as ⟨v763, s92, hinv92, h_v763⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 h_v762 dropping
          step as ⟨e_v764, he_v764⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v764 (by rw [he_v764]; rfl) h_v763 h_v4 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v764, s93, hinv93, h_v764⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 h_v762 dropping h_v763 he_v764 e_v764 v763
          step as ⟨e_v765, he_v765⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s93 e_v765 (by rw [he_v765]; rfl) h_v762 h_v764 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v765, s94, hinv94, h_v765⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 dropping h_v762 h_v764 he_v765 e_v765 v762 v764
          ite_done hinv94 hG with (eo_ite_true_rep _ hx_762 h_v765)
        · ite_branch hbv_762
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v766, s91, hinv91, h_v766⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 dropping
          step as ⟨e_v767, he_v767⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v767 (by rw [he_v767]; rfl) h_v766 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v767, s92, hinv92, h_v767⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 dropping h_v766 he_v767 e_v767 v766
          ite_done hinv92 hG with (eo_ite_false_rep _ hx_762 h_v767)
        · ite_branch hbv_762
          ite_stuck hinv90 hG with hx_762)
      store_step with h_ite_v768 as ⟨v768, s91, hinv91, h_v768⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 dropping h_ite_v768
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by rfl) hinv91 h64 as ⟨v769, s92, hinv92, h_v769⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 h_v761 h_v768 dropping
      step as ⟨e_v770, he_v770⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s92 e_v770 (by rw [he_v770]; rfl) h_v761 h_v768 h_v769 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v770, s93, hinv93, h_v770⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 h_v760 dropping h_v761 h_v768 h_v769 he_v770 e_v770 v761 v768 v769
      step as ⟨e_v771, he_v771⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s93 e_v771 (by rw [he_v771]; rfl) h_v760 h_v770 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v771, s94, hinv94, h_v771⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 dropping h_v760 h_v770 he_v771 e_v771 v760 v770
      store_step with ih.eo__24str_5fflatten s94 v771 _ hinv94 h64 (hG.rem hrem) h_v771 as ⟨v772, s95, hinv95, h_v772⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v759 dropping h_v771 v771
      step as ⟨e_v773, he_v773⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s95 e_v773 (by rw [he_v773]; rfl) h_v759 h_v772 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v773, s96, hinv96, h_v773⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping h_v759 h_v772 he_v773 e_v773 v759 v772
      ite_done hinv96 hG with (eo_ite_true_rep _ hx_759 h_v773)
    · ite_branch hbv_759
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s87 hinv87 h64 as ⟨v774, s88, hinv88, h_v774⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s88 hinv88 h64 as ⟨v775, s89, hinv89, h_v775⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 dropping
      have h_ite_v782 := (show if_62_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 v4 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_62_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s89
        rcases Store.boolean_value_term h_a0 with ⟨hx_776, hbv_776⟩ | ⟨hx_776, hbv_776⟩ | ⟨hx_776, hbv_776⟩
        · ite_branch hbv_776
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v776, s90, hinv90, h_v776⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v777, s91, hinv91, h_v777⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 h_v776 dropping
          step as ⟨e_v778, he_v778⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v778 (by rw [he_v778]; rfl) h_v777 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v778, s92, hinv92, h_v778⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 h_v776 dropping h_v777 he_v778 e_v778 v777
          step as ⟨e_v779, he_v779⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s92 e_v779 (by rw [he_v779]; rfl) h_v776 h_v778 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v779, s93, hinv93, h_v779⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 dropping h_v776 h_v778 he_v779 e_v779 v776 v778
          ite_done hinv93 hG with (eo_ite_true_rep _ hx_776 h_v779)
        · ite_branch hbv_776
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v780, s90, hinv90, h_v780⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 dropping
          step as ⟨e_v781, he_v781⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s90 e_v781 (by rw [he_v781]; rfl) h_v780 h_v4 hinv90 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v781, s91, hinv91, h_v781⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 dropping h_v780 he_v781 e_v781 v780
          ite_done hinv91 hG with (eo_ite_false_rep _ hx_776 h_v781)
        · ite_branch hbv_776
          ite_stuck hinv89 hG with hx_776)
      store_step with h_ite_v782 as ⟨v782, s90, hinv90, h_v782⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 dropping h_ite_v782
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by rfl) hinv90 h64 as ⟨v783, s91, hinv91, h_v783⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 h_v775 h_v782 dropping
      step as ⟨e_v784, he_v784⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v784 (by rw [he_v784]; rfl) h_v775 h_v782 h_v783 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v784, s92, hinv92, h_v784⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v774 dropping h_v775 h_v782 h_v783 he_v784 e_v784 v775 v782 v783
      step as ⟨e_v785, he_v785⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v785 (by rw [he_v785]; rfl) h_v774 h_v784 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v785, s93, hinv93, h_v785⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping h_v774 h_v784 he_v785 e_v785 v774 v784
      store_step with ih.eo__24str_5fflatten s93 v785 _ hinv93 h64 (hG.rem hrem) h_v785 as ⟨v786, s94, hinv94, h_v786⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping h_v785 v785
      ite_done hinv94 hG with (eo_ite_false_rep _ hx_759 h_v786)
    · ite_branch hbv_759
      ite_stuck hinv87 hG with hx_759)
  store_step with h_ite_v787 as ⟨v787, s88, hinv88, h_v787⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping h_ite_v787 hinv87 s87
  store_step with ih.eo__24str_5ftail s88 v787 _ hinv88 h64 (hG.rem hrem) h_v787 as ⟨v788, s89, hinv89, h_v788⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping h_v787 hinv88 s88 v787
  have h_ite_v817 := (show if_66_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_66_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s89
    rcases Store.boolean_value_term h_a0 with ⟨hx_789, hbv_789⟩ | ⟨hx_789, hbv_789⟩ | ⟨hx_789, hbv_789⟩
    · ite_branch hbv_789
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v789, s90, hinv90, h_v789⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v790, s91, hinv91, h_v790⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s91 hinv91 h64 as ⟨v791, s92, hinv92, h_v791⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 dropping
      have h_ite_v798 := (show if_64_eo__24eo_5fprog_5fconcat_5fcprop s92 a0 v7 ⦃ r s' => s'.Inv ∧ s92.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_64_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s92
        rcases Store.boolean_value_term h_a0 with ⟨hx_792, hbv_792⟩ | ⟨hx_792, hbv_792⟩ | ⟨hx_792, hbv_792⟩
        · ite_branch hbv_792
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s92 hinv92 h64 as ⟨v792, s93, hinv93, h_v792⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s93 hinv93 h64 as ⟨v793, s94, hinv94, h_v793⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 h_v792 dropping
          step as ⟨e_v794, he_v794⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s94 e_v794 (by rw [he_v794]; rfl) h_v793 h_v7 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v794, s95, hinv95, h_v794⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 h_v792 dropping h_v793 he_v794 e_v794 v793
          step as ⟨e_v795, he_v795⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s95 e_v795 (by rw [he_v795]; rfl) h_v792 h_v794 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v795, s96, hinv96, h_v795⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 dropping h_v792 h_v794 he_v795 e_v795 v792 v794
          ite_done hinv96 hG with (eo_ite_true_rep _ hx_792 h_v795)
        · ite_branch hbv_792
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s92 hinv92 h64 as ⟨v796, s93, hinv93, h_v796⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 dropping
          step as ⟨e_v797, he_v797⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s93 e_v797 (by rw [he_v797]; rfl) h_v796 h_v7 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v797, s94, hinv94, h_v797⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 dropping h_v796 he_v797 e_v797 v796
          ite_done hinv94 hG with (eo_ite_false_rep _ hx_792 h_v797)
        · ite_branch hbv_792
          ite_stuck hinv92 hG with hx_792)
      store_step with h_ite_v798 as ⟨v798, s93, hinv93, h_v798⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 dropping h_ite_v798
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s93 1#u32 (1) (by rfl) hinv93 h64 as ⟨v799, s94, hinv94, h_v799⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 h_v791 h_v798 dropping
      step as ⟨e_v800, he_v800⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s94 e_v800 (by rw [he_v800]; rfl) h_v791 h_v798 h_v799 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v800, s95, hinv95, h_v800⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 h_v790 dropping h_v791 h_v798 h_v799 he_v800 e_v800 v791 v798 v799
      step as ⟨e_v801, he_v801⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v801 (by rw [he_v801]; rfl) h_v790 h_v800 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v801, s96, hinv96, h_v801⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 dropping h_v790 h_v800 he_v801 e_v801 v790 v800
      store_step with ih.eo__24str_5fflatten s96 v801 _ hinv96 h64 (hG.rem hrem) h_v801 as ⟨v802, s97, hinv97, h_v802⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v789 dropping h_v801 v801
      step as ⟨e_v803, he_v803⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v803 (by rw [he_v803]; rfl) h_v789 h_v802 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v803, s98, hinv98, h_v803⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 dropping h_v789 h_v802 he_v803 hinv97 e_v803 s97 v789 v802
      ite_done hinv98 hG with (eo_ite_true_rep _ hx_789 h_v803)
    · ite_branch hbv_789
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v804, s90, hinv90, h_v804⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v805, s91, hinv91, h_v805⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 dropping
      have h_ite_v812 := (show if_65_eo__24eo_5fprog_5fconcat_5fcprop s91 a0 v7 ⦃ r s' => s'.Inv ∧ s91.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_65_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s91
        rcases Store.boolean_value_term h_a0 with ⟨hx_806, hbv_806⟩ | ⟨hx_806, hbv_806⟩ | ⟨hx_806, hbv_806⟩
        · ite_branch hbv_806
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s91 hinv91 h64 as ⟨v806, s92, hinv92, h_v806⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s92 hinv92 h64 as ⟨v807, s93, hinv93, h_v807⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 h_v806 dropping
          step as ⟨e_v808, he_v808⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s93 e_v808 (by rw [he_v808]; rfl) h_v807 h_v7 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v808, s94, hinv94, h_v808⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 h_v806 dropping h_v807 he_v808 e_v808 v807
          step as ⟨e_v809, he_v809⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s94 e_v809 (by rw [he_v809]; rfl) h_v806 h_v808 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v809, s95, hinv95, h_v809⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 dropping h_v806 h_v808 he_v809 e_v809 v806 v808
          ite_done hinv95 hG with (eo_ite_true_rep _ hx_806 h_v809)
        · ite_branch hbv_806
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s91 hinv91 h64 as ⟨v810, s92, hinv92, h_v810⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 dropping
          step as ⟨e_v811, he_v811⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v811 (by rw [he_v811]; rfl) h_v810 h_v7 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v811, s93, hinv93, h_v811⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 dropping h_v810 he_v811 e_v811 v810
          ite_done hinv93 hG with (eo_ite_false_rep _ hx_806 h_v811)
        · ite_branch hbv_806
          ite_stuck hinv91 hG with hx_806)
      store_step with h_ite_v812 as ⟨v812, s92, hinv92, h_v812⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 dropping h_ite_v812
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s92 1#u32 (1) (by rfl) hinv92 h64 as ⟨v813, s93, hinv93, h_v813⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 h_v805 h_v812 dropping
      step as ⟨e_v814, he_v814⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s93 e_v814 (by rw [he_v814]; rfl) h_v805 h_v812 h_v813 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v814, s94, hinv94, h_v814⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 h_v804 dropping h_v805 h_v812 h_v813 he_v814 e_v814 v805 v812 v813
      step as ⟨e_v815, he_v815⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s94 e_v815 (by rw [he_v815]; rfl) h_v804 h_v814 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v815, s95, hinv95, h_v815⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 dropping h_v804 h_v814 he_v815 e_v815 v804 v814
      store_step with ih.eo__24str_5fflatten s95 v815 _ hinv95 h64 (hG.rem hrem) h_v815 as ⟨v816, s96, hinv96, h_v816⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 dropping h_v815 hinv95 s95 v815
      ite_done hinv96 hG with (eo_ite_false_rep _ hx_789 h_v816)
    · ite_branch hbv_789
      ite_stuck hinv89 hG with hx_789)
  store_step with h_ite_v817 as ⟨v817, s90, hinv90, h_v817⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 h_v788 dropping h_ite_v817 hinv89 s89
  store_step with ih.eo__24str_5foverlap_5frec s90 v788 v817 _ _ hinv90 h64 (hG.rem hrem) h_v788 h_v817 as ⟨v818, s91, hinv91, h_v818⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 h_v758 dropping h_v788 h_v817 hinv90 s90 v788 v817
  step as ⟨e_v819, he_v819⟩
  store_step with Store.builtin_spec_add s91 e_v819 (by rw [he_v819]; rfl) h_v758 h_v818 hinv91 h64 as ⟨v819, s92, hinv92, h_v819⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 h_v757 dropping h_v758 h_v818 he_v819 hinv91 e_v819 s91 v758 v818
  store_step with Store.apply_mk_rep s92 v757 v819 _ _ hinv92 h64 h_v757 h_v819 as ⟨v820, s93, hinv93, h_v820⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 h_v743 dropping h_v757 h_v819 hinv92 s92 v757 v819
  store_step with Store.apply_mk_rep s93 v743 v820 _ _ hinv93 h64 h_v743 h_v820 as ⟨v821, s94, hinv94, h_v821⟩ growing hG carrying h_a0 h_v4 h_v7 h_v654 h_v655 h_v656 h_v738 h_v742 dropping h_v743 h_v820 hinv93 s93 v743 v820
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_78 n ih s94 v742 v821 v738 v656 v655 a0 v4 v7 v654 hinv94 h64 (hG.rem hrem) h_v742 h_v821 h_v738 h_v656 h_v655 h_a0 h_v4 h_v7 h_v654 (by ns_tac) hn_a0 hn_v4 hn_v7 unfolding more_78_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v907, s118, hinv118, h_v907⟩ growing hG
  tail_done hinv118 hG with h_v907

set_option maxHeartbeats 3420000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_74 (n : Nat) (ih : Specs n) (s46 : Store) (a0 v7 v621 v591 v590 v576 v24 v4 : Term) {x_a0 x_v7 x_v621 x_v591 x_v590 x_v24 x_v4 : Eo.Term}
    (hinv46 : s46.Inv) (h64 : Platform64) (hrem : s46.remaining ≤ n) (h_a0 : Represents.rep s46 a0 x_a0) (h_v7 : Represents.rep s46 v7 x_v7) (h_v621 : Represents.rep s46 v621 x_v621) (h_v591 : Represents.rep s46 v591 x_v591) (h_v590 : Represents.rep s46 v590 x_v590) (h_v576 : Represents.rep s46 v576 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v24 : Represents.rep s46 v24 x_v24) (h_v4 : Represents.rep s46 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v591 : x_v591 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    more_74_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 v7 v621 v591 v590 v576 v24 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply x_v590 (Eo.__eo_add x_v591 (__str_overlap_rec x_v621 (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))))))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (__str_tail (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_74_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s46
  have h_ite_v650 := (show if_52_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_52_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s46
    rcases Store.boolean_value_term h_a0 with ⟨hx_622, hbv_622⟩ | ⟨hx_622, hbv_622⟩ | ⟨hx_622, hbv_622⟩
    · ite_branch hbv_622
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v622, s47, hinv47, h_v622⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v623, s48, hinv48, h_v623⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v624, s49, hinv49, h_v624⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 dropping
      have h_ite_v631 := (show if_50_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v7 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_50_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s49
        rcases Store.boolean_value_term h_a0 with ⟨hx_625, hbv_625⟩ | ⟨hx_625, hbv_625⟩ | ⟨hx_625, hbv_625⟩
        · ite_branch hbv_625
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v625, s50, hinv50, h_v625⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v626, s51, hinv51, h_v626⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 h_v625 dropping
          step as ⟨e_v627, he_v627⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v627 (by rw [he_v627]; rfl) h_v626 h_v7 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v627, s52, hinv52, h_v627⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 h_v625 dropping h_v626 he_v627 e_v627 v626
          step as ⟨e_v628, he_v628⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v628 (by rw [he_v628]; rfl) h_v625 h_v627 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v628, s53, hinv53, h_v628⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 dropping h_v625 h_v627 he_v628 e_v628 v625 v627
          ite_done hinv53 hG with (eo_ite_true_rep _ hx_625 h_v628)
        · ite_branch hbv_625
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v629, s50, hinv50, h_v629⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 dropping
          step as ⟨e_v630, he_v630⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v630 (by rw [he_v630]; rfl) h_v629 h_v7 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v630, s51, hinv51, h_v630⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 dropping h_v629 he_v630 e_v630 v629
          ite_done hinv51 hG with (eo_ite_false_rep _ hx_625 h_v630)
        · ite_branch hbv_625
          ite_stuck hinv49 hG with hx_625)
      store_step with h_ite_v631 as ⟨v631, s50, hinv50, h_v631⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 dropping h_ite_v631
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s50 1#u32 (1) (by rfl) hinv50 h64 as ⟨v632, s51, hinv51, h_v632⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 h_v624 h_v631 dropping
      step as ⟨e_v633, he_v633⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v633 (by rw [he_v633]; rfl) h_v624 h_v631 h_v632 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v633, s52, hinv52, h_v633⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 h_v623 dropping h_v624 h_v631 h_v632 he_v633 e_v633 v624 v631 v632
      step as ⟨e_v634, he_v634⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v634 (by rw [he_v634]; rfl) h_v623 h_v633 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v634, s53, hinv53, h_v634⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 dropping h_v623 h_v633 he_v634 e_v634 v623 v633
      store_step with ih.eo__24str_5fflatten s53 v634 _ hinv53 h64 (hG.rem hrem) h_v634 as ⟨v635, s54, hinv54, h_v635⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v622 dropping h_v634 v634
      step as ⟨e_v636, he_v636⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v636 (by rw [he_v636]; rfl) h_v622 h_v635 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v636, s55, hinv55, h_v636⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 dropping h_v622 h_v635 he_v636 e_v636 v622 v635
      ite_done hinv55 hG with (eo_ite_true_rep _ hx_622 h_v636)
    · ite_branch hbv_622
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v637, s47, hinv47, h_v637⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v638, s48, hinv48, h_v638⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 dropping
      have h_ite_v645 := (show if_51_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v7 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_51_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s48
        rcases Store.boolean_value_term h_a0 with ⟨hx_639, hbv_639⟩ | ⟨hx_639, hbv_639⟩ | ⟨hx_639, hbv_639⟩
        · ite_branch hbv_639
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v639, s49, hinv49, h_v639⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v640, s50, hinv50, h_v640⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 h_v639 dropping
          step as ⟨e_v641, he_v641⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v641 (by rw [he_v641]; rfl) h_v640 h_v7 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v641, s51, hinv51, h_v641⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 h_v639 dropping h_v640 he_v641 e_v641 v640
          step as ⟨e_v642, he_v642⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v642 (by rw [he_v642]; rfl) h_v639 h_v641 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v642, s52, hinv52, h_v642⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 dropping h_v639 h_v641 he_v642 e_v642 v639 v641
          ite_done hinv52 hG with (eo_ite_true_rep _ hx_639 h_v642)
        · ite_branch hbv_639
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v643, s49, hinv49, h_v643⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 dropping
          step as ⟨e_v644, he_v644⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v644 (by rw [he_v644]; rfl) h_v643 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v644, s50, hinv50, h_v644⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 dropping h_v643 he_v644 e_v644 v643
          ite_done hinv50 hG with (eo_ite_false_rep _ hx_639 h_v644)
        · ite_branch hbv_639
          ite_stuck hinv48 hG with hx_639)
      store_step with h_ite_v645 as ⟨v645, s49, hinv49, h_v645⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 dropping h_ite_v645
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s49 1#u32 (1) (by rfl) hinv49 h64 as ⟨v646, s50, hinv50, h_v646⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 h_v638 h_v645 dropping
      step as ⟨e_v647, he_v647⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v647 (by rw [he_v647]; rfl) h_v638 h_v645 h_v646 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v647, s51, hinv51, h_v647⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 h_v637 dropping h_v638 h_v645 h_v646 he_v647 e_v647 v638 v645 v646
      step as ⟨e_v648, he_v648⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v648 (by rw [he_v648]; rfl) h_v637 h_v647 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v648, s52, hinv52, h_v648⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 dropping h_v637 h_v647 he_v648 e_v648 v637 v647
      store_step with ih.eo__24str_5fflatten s52 v648 _ hinv52 h64 (hG.rem hrem) h_v648 as ⟨v649, s53, hinv53, h_v649⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 dropping h_v648 v648
      ite_done hinv53 hG with (eo_ite_false_rep _ hx_622 h_v649)
    · ite_branch hbv_622
      ite_stuck hinv46 hG with hx_622)
  store_step with h_ite_v650 as ⟨v650, s47, hinv47, h_v650⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 h_v621 dropping h_ite_v650 s46
  store_step with ih.eo__24str_5foverlap_5frec s47 v621 v650 _ _ hinv47 h64 (hG.rem hrem) h_v621 h_v650 as ⟨v651, s48, hinv48, h_v651⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 h_v591 dropping h_v621 h_v650 hinv47 s47 v621 v650
  step as ⟨e_v652, he_v652⟩
  store_step with Store.builtin_spec_add s48 e_v652 (by rw [he_v652]; rfl) h_v591 h_v651 hinv48 h64 as ⟨v652, s49, hinv49, h_v652⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 h_v590 dropping h_v591 h_v651 he_v652 hinv48 e_v652 s48 v651
  store_step with Store.apply_mk_rep s49 v590 v652 _ _ hinv49 h64 h_v590 h_v652 as ⟨v653, s50, hinv50, h_v653⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v576 dropping h_v590 h_v652 hinv49 s49 v590 v652
  store_step with Store.apply_mk_rep s50 v576 v653 _ _ hinv50 h64 h_v576 h_v653 as ⟨v654, s51, hinv51, h_v654⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v576 h_v653 hinv50 s50 v576 v653
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v655, s52, hinv52, h_v655⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 dropping hinv51 s51
  store_step with CtorSpec.eo__40purify.constant s52 hinv52 h64 as ⟨v656, s53, hinv53, h_v656⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2esubstr.constant s53 hinv53 h64 as ⟨v657, s54, hinv54, h_v657⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 dropping hinv53 s53
  store_step with Store.apply_rep s54 v657 v24 _ _ hinv54 h64 h_v657 h_v24 (by ns_tac) (by ns_tac) as ⟨v658, s55, hinv55, h_v658⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 dropping h_v657 hinv54 s54 v657
  store_step with CtorSpec.eo_str_2elen.constant s55 hinv55 h64 as ⟨v659, s56, hinv56, h_v659⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2esubstr.constant s56 hinv56 h64 as ⟨v660, s57, hinv57, h_v660⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 dropping hinv56 s56
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v661, s58, hinv58, h_v661⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 dropping hinv57 s57
  have h_ite_v668 := (show if_53_eo__24eo_5fprog_5fconcat_5fcprop s58 a0 v4 ⦃ r s' => s'.Inv ∧ s58.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_53_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s58
    rcases Store.boolean_value_term h_a0 with ⟨hx_662, hbv_662⟩ | ⟨hx_662, hbv_662⟩ | ⟨hx_662, hbv_662⟩
    · ite_branch hbv_662
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s58 hinv58 h64 as ⟨v662, s59, hinv59, h_v662⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s59 hinv59 h64 as ⟨v663, s60, hinv60, h_v663⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 h_v662 dropping
      step as ⟨e_v664, he_v664⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s60 e_v664 (by rw [he_v664]; rfl) h_v663 h_v4 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v664, s61, hinv61, h_v664⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 h_v662 dropping h_v663 he_v664 e_v664 v663
      step as ⟨e_v665, he_v665⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s61 e_v665 (by rw [he_v665]; rfl) h_v662 h_v664 hinv61 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v665, s62, hinv62, h_v665⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 dropping h_v662 h_v664 he_v665 e_v665 v662 v664
      ite_done hinv62 hG with (eo_ite_true_rep _ hx_662 h_v665)
    · ite_branch hbv_662
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s58 hinv58 h64 as ⟨v666, s59, hinv59, h_v666⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 dropping
      step as ⟨e_v667, he_v667⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s59 e_v667 (by rw [he_v667]; rfl) h_v666 h_v4 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v667, s60, hinv60, h_v667⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 dropping h_v666 he_v667 e_v667 v666
      ite_done hinv60 hG with (eo_ite_false_rep _ hx_662 h_v667)
    · ite_branch hbv_662
      ite_stuck hinv58 hG with hx_662)
  store_step with h_ite_v668 as ⟨v668, s59, hinv59, h_v668⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 dropping h_ite_v668 hinv58 s58
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s59 0#u32 (0) (by rfl) hinv59 h64 as ⟨v669, s60, hinv60, h_v669⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 h_v661 h_v668 dropping hinv59 s59
  step as ⟨e_v670, he_v670⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s60 e_v670 (by rw [he_v670]; rfl) h_v661 h_v668 h_v669 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v670, s61, hinv61, h_v670⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v660 dropping h_v661 h_v668 h_v669 he_v670 hinv60 e_v670 s60 v661 v668 v669
  store_step with Store.apply_mk_rep s61 v660 v670 _ _ hinv61 h64 h_v660 h_v670 as ⟨v671, s62, hinv62, h_v671⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 dropping h_v660 h_v670 hinv61 s61 v660 v670
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s62 0#u32 (0) (by rfl) hinv62 h64 as ⟨v672, s63, hinv63, h_v672⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v671 dropping hinv62 s62
  store_step with Store.apply_mk_rep s63 v671 v672 _ _ hinv63 h64 h_v671 h_v672 as ⟨v673, s64, hinv64, h_v673⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 dropping h_v671 h_v672 hinv63 s63 v671 v672
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 1#u32 (1) (by rfl) hinv64 h64 as ⟨v674, s65, hinv65, h_v674⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 dropping hinv64 s64
  have h_ite_v703 := (show if_56_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_56_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s65
    rcases Store.boolean_value_term h_a0 with ⟨hx_675, hbv_675⟩ | ⟨hx_675, hbv_675⟩ | ⟨hx_675, hbv_675⟩
    · ite_branch hbv_675
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v675, s66, hinv66, h_v675⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v676, s67, hinv67, h_v676⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v677, s68, hinv68, h_v677⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 dropping
      have h_ite_v684 := (show if_54_eo__24eo_5fprog_5fconcat_5fcprop s68 a0 v4 ⦃ r s' => s'.Inv ∧ s68.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_54_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s68
        rcases Store.boolean_value_term h_a0 with ⟨hx_678, hbv_678⟩ | ⟨hx_678, hbv_678⟩ | ⟨hx_678, hbv_678⟩
        · ite_branch hbv_678
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v678, s69, hinv69, h_v678⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v679, s70, hinv70, h_v679⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 h_v678 dropping
          step as ⟨e_v680, he_v680⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v680 (by rw [he_v680]; rfl) h_v679 h_v4 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v680, s71, hinv71, h_v680⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 h_v678 dropping h_v679 he_v680 e_v680 v679
          step as ⟨e_v681, he_v681⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s71 e_v681 (by rw [he_v681]; rfl) h_v678 h_v680 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v681, s72, hinv72, h_v681⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 dropping h_v678 h_v680 he_v681 e_v681 v678 v680
          ite_done hinv72 hG with (eo_ite_true_rep _ hx_678 h_v681)
        · ite_branch hbv_678
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v682, s69, hinv69, h_v682⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 dropping
          step as ⟨e_v683, he_v683⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s69 e_v683 (by rw [he_v683]; rfl) h_v682 h_v4 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v683, s70, hinv70, h_v683⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 dropping h_v682 he_v683 e_v683 v682
          ite_done hinv70 hG with (eo_ite_false_rep _ hx_678 h_v683)
        · ite_branch hbv_678
          ite_stuck hinv68 hG with hx_678)
      store_step with h_ite_v684 as ⟨v684, s69, hinv69, h_v684⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 dropping h_ite_v684
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s69 0#u32 (0) (by rfl) hinv69 h64 as ⟨v685, s70, hinv70, h_v685⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 h_v677 h_v684 dropping
      step as ⟨e_v686, he_v686⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s70 e_v686 (by rw [he_v686]; rfl) h_v677 h_v684 h_v685 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v686, s71, hinv71, h_v686⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 h_v676 dropping h_v677 h_v684 h_v685 he_v686 e_v686 v677 v684 v685
      step as ⟨e_v687, he_v687⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v687 (by rw [he_v687]; rfl) h_v676 h_v686 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v687, s72, hinv72, h_v687⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 dropping h_v676 h_v686 he_v687 e_v687 v676 v686
      store_step with ih.eo__24str_5fflatten s72 v687 _ hinv72 h64 (hG.rem hrem) h_v687 as ⟨v688, s73, hinv73, h_v688⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v675 dropping h_v687 v687
      step as ⟨e_v689, he_v689⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v689 (by rw [he_v689]; rfl) h_v675 h_v688 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v689, s74, hinv74, h_v689⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping h_v675 h_v688 he_v689 e_v689 v675 v688
      ite_done hinv74 hG with (eo_ite_true_rep _ hx_675 h_v689)
    · ite_branch hbv_675
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v690, s66, hinv66, h_v690⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v691, s67, hinv67, h_v691⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 dropping
      have h_ite_v698 := (show if_55_eo__24eo_5fprog_5fconcat_5fcprop s67 a0 v4 ⦃ r s' => s'.Inv ∧ s67.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_55_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s67
        rcases Store.boolean_value_term h_a0 with ⟨hx_692, hbv_692⟩ | ⟨hx_692, hbv_692⟩ | ⟨hx_692, hbv_692⟩
        · ite_branch hbv_692
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v692, s68, hinv68, h_v692⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v693, s69, hinv69, h_v693⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 h_v692 dropping
          step as ⟨e_v694, he_v694⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s69 e_v694 (by rw [he_v694]; rfl) h_v693 h_v4 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v694, s70, hinv70, h_v694⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 h_v692 dropping h_v693 he_v694 e_v694 v693
          step as ⟨e_v695, he_v695⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s70 e_v695 (by rw [he_v695]; rfl) h_v692 h_v694 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v695, s71, hinv71, h_v695⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 dropping h_v692 h_v694 he_v695 e_v695 v692 v694
          ite_done hinv71 hG with (eo_ite_true_rep _ hx_692 h_v695)
        · ite_branch hbv_692
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v696, s68, hinv68, h_v696⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 dropping
          step as ⟨e_v697, he_v697⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v697 (by rw [he_v697]; rfl) h_v696 h_v4 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v697, s69, hinv69, h_v697⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 dropping h_v696 he_v697 e_v697 v696
          ite_done hinv69 hG with (eo_ite_false_rep _ hx_692 h_v697)
        · ite_branch hbv_692
          ite_stuck hinv67 hG with hx_692)
      store_step with h_ite_v698 as ⟨v698, s68, hinv68, h_v698⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 dropping h_ite_v698
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s68 0#u32 (0) (by rfl) hinv68 h64 as ⟨v699, s69, hinv69, h_v699⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 h_v691 h_v698 dropping
      step as ⟨e_v700, he_v700⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s69 e_v700 (by rw [he_v700]; rfl) h_v691 h_v698 h_v699 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v700, s70, hinv70, h_v700⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v690 dropping h_v691 h_v698 h_v699 he_v700 e_v700 v691 v698 v699
      step as ⟨e_v701, he_v701⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v701 (by rw [he_v701]; rfl) h_v690 h_v700 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v701, s71, hinv71, h_v701⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping h_v690 h_v700 he_v701 e_v701 v690 v700
      store_step with ih.eo__24str_5fflatten s71 v701 _ hinv71 h64 (hG.rem hrem) h_v701 as ⟨v702, s72, hinv72, h_v702⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping h_v701 v701
      ite_done hinv72 hG with (eo_ite_false_rep _ hx_675 h_v702)
    · ite_branch hbv_675
      ite_stuck hinv65 hG with hx_675)
  store_step with h_ite_v703 as ⟨v703, s66, hinv66, h_v703⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping h_ite_v703 hinv65 s65
  store_step with ih.eo__24str_5ftail s66 v703 _ hinv66 h64 (hG.rem hrem) h_v703 as ⟨v704, s67, hinv67, h_v704⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping h_v703 hinv66 s66 v703
  have h_ite_v733 := (show if_59_eo__24eo_5fprog_5fconcat_5fcprop s67 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s67.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_59_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s67
    rcases Store.boolean_value_term h_a0 with ⟨hx_705, hbv_705⟩ | ⟨hx_705, hbv_705⟩ | ⟨hx_705, hbv_705⟩
    · ite_branch hbv_705
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v705, s68, hinv68, h_v705⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v706, s69, hinv69, h_v706⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v707, s70, hinv70, h_v707⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 dropping
      have h_ite_v714 := (show if_57_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 v7 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_57_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s70
        rcases Store.boolean_value_term h_a0 with ⟨hx_708, hbv_708⟩ | ⟨hx_708, hbv_708⟩ | ⟨hx_708, hbv_708⟩
        · ite_branch hbv_708
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v708, s71, hinv71, h_v708⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v709, s72, hinv72, h_v709⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 h_v708 dropping
          step as ⟨e_v710, he_v710⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v710 (by rw [he_v710]; rfl) h_v709 h_v7 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v710, s73, hinv73, h_v710⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 h_v708 dropping h_v709 he_v710 e_v710 v709
          step as ⟨e_v711, he_v711⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v711 (by rw [he_v711]; rfl) h_v708 h_v710 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v711, s74, hinv74, h_v711⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 dropping h_v708 h_v710 he_v711 e_v711 v708 v710
          ite_done hinv74 hG with (eo_ite_true_rep _ hx_708 h_v711)
        · ite_branch hbv_708
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v712, s71, hinv71, h_v712⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 dropping
          step as ⟨e_v713, he_v713⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v713 (by rw [he_v713]; rfl) h_v712 h_v7 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v713, s72, hinv72, h_v713⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 dropping h_v712 he_v713 e_v713 v712
          ite_done hinv72 hG with (eo_ite_false_rep _ hx_708 h_v713)
        · ite_branch hbv_708
          ite_stuck hinv70 hG with hx_708)
      store_step with h_ite_v714 as ⟨v714, s71, hinv71, h_v714⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 dropping h_ite_v714
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s71 1#u32 (1) (by rfl) hinv71 h64 as ⟨v715, s72, hinv72, h_v715⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 h_v707 h_v714 dropping
      step as ⟨e_v716, he_v716⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v716 (by rw [he_v716]; rfl) h_v707 h_v714 h_v715 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v716, s73, hinv73, h_v716⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 h_v706 dropping h_v707 h_v714 h_v715 he_v716 e_v716 v707 v714 v715
      step as ⟨e_v717, he_v717⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v717 (by rw [he_v717]; rfl) h_v706 h_v716 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v717, s74, hinv74, h_v717⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 dropping h_v706 h_v716 he_v717 e_v717 v706 v716
      store_step with ih.eo__24str_5fflatten s74 v717 _ hinv74 h64 (hG.rem hrem) h_v717 as ⟨v718, s75, hinv75, h_v718⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v705 dropping h_v717 v717
      step as ⟨e_v719, he_v719⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v719 (by rw [he_v719]; rfl) h_v705 h_v718 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v719, s76, hinv76, h_v719⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 dropping h_v705 h_v718 he_v719 hinv75 e_v719 s75 v705 v718
      ite_done hinv76 hG with (eo_ite_true_rep _ hx_705 h_v719)
    · ite_branch hbv_705
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v720, s68, hinv68, h_v720⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v721, s69, hinv69, h_v721⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 dropping
      have h_ite_v728 := (show if_58_eo__24eo_5fprog_5fconcat_5fcprop s69 a0 v7 ⦃ r s' => s'.Inv ∧ s69.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_58_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s69
        rcases Store.boolean_value_term h_a0 with ⟨hx_722, hbv_722⟩ | ⟨hx_722, hbv_722⟩ | ⟨hx_722, hbv_722⟩
        · ite_branch hbv_722
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v722, s70, hinv70, h_v722⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v723, s71, hinv71, h_v723⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 h_v722 dropping
          step as ⟨e_v724, he_v724⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v724 (by rw [he_v724]; rfl) h_v723 h_v7 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v724, s72, hinv72, h_v724⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 h_v722 dropping h_v723 he_v724 e_v724 v723
          step as ⟨e_v725, he_v725⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v725 (by rw [he_v725]; rfl) h_v722 h_v724 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v725, s73, hinv73, h_v725⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 dropping h_v722 h_v724 he_v725 e_v725 v722 v724
          ite_done hinv73 hG with (eo_ite_true_rep _ hx_722 h_v725)
        · ite_branch hbv_722
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v726, s70, hinv70, h_v726⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 dropping
          step as ⟨e_v727, he_v727⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v727 (by rw [he_v727]; rfl) h_v726 h_v7 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v727, s71, hinv71, h_v727⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 dropping h_v726 he_v727 e_v727 v726
          ite_done hinv71 hG with (eo_ite_false_rep _ hx_722 h_v727)
        · ite_branch hbv_722
          ite_stuck hinv69 hG with hx_722)
      store_step with h_ite_v728 as ⟨v728, s70, hinv70, h_v728⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 dropping h_ite_v728
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s70 1#u32 (1) (by rfl) hinv70 h64 as ⟨v729, s71, hinv71, h_v729⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 h_v721 h_v728 dropping
      step as ⟨e_v730, he_v730⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s71 e_v730 (by rw [he_v730]; rfl) h_v721 h_v728 h_v729 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v730, s72, hinv72, h_v730⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 h_v720 dropping h_v721 h_v728 h_v729 he_v730 hinv71 e_v730 s71 v721 v728 v729
      step as ⟨e_v731, he_v731⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v731 (by rw [he_v731]; rfl) h_v720 h_v730 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v731, s73, hinv73, h_v731⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 dropping h_v720 h_v730 he_v731 hinv72 e_v731 s72 v720 v730
      store_step with ih.eo__24str_5fflatten s73 v731 _ hinv73 h64 (hG.rem hrem) h_v731 as ⟨v732, s74, hinv74, h_v732⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 dropping h_v731 hinv73 s73 v731
      ite_done hinv74 hG with (eo_ite_false_rep _ hx_705 h_v732)
    · ite_branch hbv_705
      ite_stuck hinv67 hG with hx_705)
  store_step with h_ite_v733 as ⟨v733, s68, hinv68, h_v733⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 h_v704 dropping h_ite_v733 hinv67 s67
  store_step with ih.eo__24str_5foverlap_5frec s68 v704 v733 _ _ hinv68 h64 (hG.rem hrem) h_v704 h_v733 as ⟨v734, s69, hinv69, h_v734⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 h_v674 dropping h_v704 h_v733 hinv68 s68 v704 v733
  step as ⟨e_v735, he_v735⟩
  store_step with Store.builtin_spec_add s69 e_v735 (by rw [he_v735]; rfl) h_v674 h_v734 hinv69 h64 as ⟨v735, s70, hinv70, h_v735⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v654 h_v655 h_v656 h_v658 h_v659 h_v673 dropping h_v674 h_v734 he_v735 hinv69 e_v735 s69 v674 v734
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_76 n ih s70 v673 v735 v659 v658 v24 a0 v4 v7 v656 v655 v654 hinv70 h64 (hG.rem hrem) h_v673 h_v735 h_v659 h_v658 h_v24 h_a0 h_v4 h_v7 h_v656 h_v655 h_v654 (by ns_tac) hn_v24 hn_a0 hn_v4 hn_v7 unfolding more_76_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v907, s118, hinv118, h_v907⟩ growing hG
  tail_done hinv118 hG with h_v907

end pathos_compiled_checker
