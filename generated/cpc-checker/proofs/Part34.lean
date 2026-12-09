module
public import $PROOFS$.Head
public import $PROOFS$.Part33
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
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_172 (n : Nat) (ih : Specs n) (s35 : Store) (v1159 v1166 v1158 a0 v4 v7 v1157 v1156 v24 v1154 v1153 v1152 : Term) {x_v1166 x_a0 x_v4 x_v7 x_v1156 x_v24 x_v1152 : Eo.Term}
    (hinv35 : s35.Inv) (h64 : Platform64) (hrem : s35.remaining ≤ n) (h_v1159 : Represents.rep s35 v1159 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v1166 : Represents.rep s35 v1166 x_v1166) (h_v1158 : Represents.rep s35 v1158 (Eo.Term.UOp Eo.UserOp.str_substr)) (h_a0 : Represents.rep s35 a0 x_a0) (h_v4 : Represents.rep s35 v4 x_v4) (h_v7 : Represents.rep s35 v7 x_v7) (h_v1157 : Represents.rep s35 v1157 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v1156 : Represents.rep s35 v1156 x_v1156) (h_v24 : Represents.rep s35 v24 x_v24) (h_v1154 : Represents.rep s35 v1154 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v1153 : Represents.rep s35 v1153 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v1152 : Represents.rep s35 v1152 x_v1152) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v1156 : x_v1156 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) :
    more_172_eo__24eo_5fprog_5fconcat_5fcprop s35 v1159 v1166 v1158 a0 v4 v7 v1157 v1156 v24 v1154 v1153 v1152 ⦃ r s' => s'.Inv ∧ s35.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v1152 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.__eo_mk_apply x_v1156 (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) x_v1166 (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))))))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_172_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s35
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s35 0#u32 (0) (by rfl) hinv35 h64 as ⟨v1167, s36, hinv36, h_v1167⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1166 dropping hinv35 s35
  step as ⟨e_v1168, he_v1168⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s36 e_v1168 (by rw [he_v1168]; rfl) h_v1159 h_v1166 h_v1167 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1168, s37, hinv37, h_v1168⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 dropping h_v1159 h_v1166 h_v1167 he_v1168 hinv36 e_v1168 s36 v1167
  store_step with Store.apply_mk_rep s37 v1158 v1168 _ _ hinv37 h64 h_v1158 h_v1168 as ⟨v1169, s38, hinv38, h_v1169⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1158 h_v1168 hinv37 s37 v1158 v1168
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by rfl) hinv38 h64 as ⟨v1170, s39, hinv39, h_v1170⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1169 dropping hinv38 s38
  store_step with Store.apply_mk_rep s39 v1169 v1170 _ _ hinv39 h64 h_v1169 h_v1170 as ⟨v1171, s40, hinv40, h_v1171⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1169 h_v1170 hinv39 s39 v1169 v1170
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s40 1#u32 (1) (by rfl) hinv40 h64 as ⟨v1172, s41, hinv41, h_v1172⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 dropping hinv40 s40
  have h_ite_v1279 := (show if_133_eo__24eo_5fprog_5fconcat_5fcprop s41 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s41.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_133_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s41
    rcases Store.boolean_value_term h_a0 with ⟨hx_1173, hbv_1173⟩ | ⟨hx_1173, hbv_1173⟩ | ⟨hx_1173, hbv_1173⟩
    · ite_branch hbv_1173
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v1173, s42, hinv42, h_v1173⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1174, s43, hinv43, h_v1174⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 dropping
      have h_ite_v1223 := (show if_126_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_126_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s43
        rcases Store.boolean_value_term h_a0 with ⟨hx_1175, hbv_1175⟩ | ⟨hx_1175, hbv_1175⟩ | ⟨hx_1175, hbv_1175⟩
        · ite_branch hbv_1175
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1175, s44, hinv44, h_v1175⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping
          have h_ite_v1182 := (show if_121_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_121_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s44
            rcases Store.boolean_value_term h_a0 with ⟨hx_1176, hbv_1176⟩ | ⟨hx_1176, hbv_1176⟩ | ⟨hx_1176, hbv_1176⟩
            · ite_branch hbv_1176
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1176, s45, hinv45, h_v1176⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1177, s46, hinv46, h_v1177⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 h_v1176 dropping
              step as ⟨e_v1178, he_v1178⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1178 (by rw [he_v1178]; rfl) h_v1177 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1178, s47, hinv47, h_v1178⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 h_v1176 dropping h_v1177 he_v1178 e_v1178 v1177
              step as ⟨e_v1179, he_v1179⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1179 (by rw [he_v1179]; rfl) h_v1176 h_v1178 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1179, s48, hinv48, h_v1179⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping h_v1176 h_v1178 he_v1179 e_v1179 v1176 v1178
              ite_done hinv48 hG with (eo_ite_true_rep _ hx_1176 h_v1179)
            · ite_branch hbv_1176
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1180, s45, hinv45, h_v1180⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping
              step as ⟨e_v1181, he_v1181⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1181 (by rw [he_v1181]; rfl) h_v1180 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1181, s46, hinv46, h_v1181⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping h_v1180 he_v1181 e_v1181 v1180
              ite_done hinv46 hG with (eo_ite_false_rep _ hx_1176 h_v1181)
            · ite_branch hbv_1176
              ite_stuck hinv44 hG with hx_1176)
          store_step with h_ite_v1182 as ⟨v1182, s45, hinv45, h_v1182⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping h_ite_v1182
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by rfl) hinv45 h64 as ⟨v1183, s46, hinv46, h_v1183⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 h_v1182 dropping
          step as ⟨e_v1184, he_v1184⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1184 (by rw [he_v1184]; rfl) h_v1175 h_v1182 h_v1183 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1184, s47, hinv47, h_v1184⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1175 h_v1182 h_v1183 he_v1184 e_v1184 v1175 v1182 v1183
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by rfl) hinv47 h64 as ⟨v1185, s48, hinv48, h_v1185⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1186, s49, hinv49, h_v1186⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping
          have h_ite_v1193 := (show if_122_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v4 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_122_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s49
            rcases Store.boolean_value_term h_a0 with ⟨hx_1187, hbv_1187⟩ | ⟨hx_1187, hbv_1187⟩ | ⟨hx_1187, hbv_1187⟩
            · ite_branch hbv_1187
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1187, s50, hinv50, h_v1187⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v1188, s51, hinv51, h_v1188⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1187 dropping
              step as ⟨e_v1189, he_v1189⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v1189 (by rw [he_v1189]; rfl) h_v1188 h_v4 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1189, s52, hinv52, h_v1189⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1187 dropping h_v1188 he_v1189 e_v1189 v1188
              step as ⟨e_v1190, he_v1190⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1190 (by rw [he_v1190]; rfl) h_v1187 h_v1189 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1190, s53, hinv53, h_v1190⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_v1187 h_v1189 he_v1190 e_v1190 v1187 v1189
              ite_done hinv53 hG with (eo_ite_true_rep _ hx_1187 h_v1190)
            · ite_branch hbv_1187
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1191, s50, hinv50, h_v1191⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping
              step as ⟨e_v1192, he_v1192⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1192 (by rw [he_v1192]; rfl) h_v1191 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1192, s51, hinv51, h_v1192⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_v1191 he_v1192 e_v1192 v1191
              ite_done hinv51 hG with (eo_ite_false_rep _ hx_1187 h_v1192)
            · ite_branch hbv_1187
              ite_stuck hinv49 hG with hx_1187)
          store_step with h_ite_v1193 as ⟨v1193, s50, hinv50, h_v1193⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_ite_v1193
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by rfl) hinv50 h64 as ⟨v1194, s51, hinv51, h_v1194⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1193 dropping
          step as ⟨e_v1195, he_v1195⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1195 (by rw [he_v1195]; rfl) h_v1186 h_v1193 h_v1194 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1195, s52, hinv52, h_v1195⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1186 h_v1193 h_v1194 he_v1195 e_v1195 v1186 v1193 v1194
          step as ⟨e_v1196, he_v1196⟩
          store_step with Store.builtin_spec_len s52 e_v1196 (by rw [he_v1196]; rfl) h_v1195 hinv52 h64 as ⟨v1196, s53, hinv53, h_v1196⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1195 he_v1196 e_v1196 v1195
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s53 2#u32 (-2) (by rfl) hinv53 h64 as ⟨v1197, s54, hinv54, h_v1197⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1196 dropping
          step as ⟨e_v1198, he_v1198⟩
          store_step with Store.builtin_spec_add s54 e_v1198 (by rw [he_v1198]; rfl) h_v1196 h_v1197 hinv54 h64 as ⟨v1198, s55, hinv55, h_v1198⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1196 h_v1197 he_v1198 e_v1198 v1196 v1197
          step as ⟨e_v1199, he_v1199⟩
          store_step with Store.builtin_spec_extract s55 e_v1199 (by rw [he_v1199]; rfl) h_v1184 h_v1185 h_v1198 hinv55 h64 as ⟨v1199, s56, hinv56, h_v1199⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1184 h_v1185 h_v1198 he_v1199 e_v1199 v1184 v1185 v1198
          ite_done hinv56 hG with (eo_ite_true_rep _ hx_1175 h_v1199)
        · ite_branch hbv_1175
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1200, s44, hinv44, h_v1200⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping
          have h_ite_v1207 := (show if_123_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_123_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s44
            rcases Store.boolean_value_term h_a0 with ⟨hx_1201, hbv_1201⟩ | ⟨hx_1201, hbv_1201⟩ | ⟨hx_1201, hbv_1201⟩
            · ite_branch hbv_1201
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1201, s45, hinv45, h_v1201⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1202, s46, hinv46, h_v1202⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 h_v1201 dropping
              step as ⟨e_v1203, he_v1203⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1203 (by rw [he_v1203]; rfl) h_v1202 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1203, s47, hinv47, h_v1203⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 h_v1201 dropping h_v1202 he_v1203 e_v1203 v1202
              step as ⟨e_v1204, he_v1204⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1204 (by rw [he_v1204]; rfl) h_v1201 h_v1203 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1204, s48, hinv48, h_v1204⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping h_v1201 h_v1203 he_v1204 e_v1204 v1201 v1203
              ite_done hinv48 hG with (eo_ite_true_rep _ hx_1201 h_v1204)
            · ite_branch hbv_1201
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1205, s45, hinv45, h_v1205⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping
              step as ⟨e_v1206, he_v1206⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1206 (by rw [he_v1206]; rfl) h_v1205 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1206, s46, hinv46, h_v1206⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping h_v1205 he_v1206 e_v1206 v1205
              ite_done hinv46 hG with (eo_ite_false_rep _ hx_1201 h_v1206)
            · ite_branch hbv_1201
              ite_stuck hinv44 hG with hx_1201)
          store_step with h_ite_v1207 as ⟨v1207, s45, hinv45, h_v1207⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping h_ite_v1207
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by rfl) hinv45 h64 as ⟨v1208, s46, hinv46, h_v1208⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 h_v1207 dropping
          step as ⟨e_v1209, he_v1209⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1209 (by rw [he_v1209]; rfl) h_v1200 h_v1207 h_v1208 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1209, s47, hinv47, h_v1209⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1200 h_v1207 h_v1208 he_v1209 e_v1209 v1200 v1207 v1208
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s47 1#u32 (1) (by rfl) hinv47 h64 as ⟨v1210, s48, hinv48, h_v1210⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1211, s49, hinv49, h_v1211⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 dropping
          have h_ite_v1218 := (show if_124_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v4 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_124_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s49
            rcases Store.boolean_value_term h_a0 with ⟨hx_1212, hbv_1212⟩ | ⟨hx_1212, hbv_1212⟩ | ⟨hx_1212, hbv_1212⟩
            · ite_branch hbv_1212
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1212, s50, hinv50, h_v1212⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v1213, s51, hinv51, h_v1213⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1212 dropping
              step as ⟨e_v1214, he_v1214⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v1214 (by rw [he_v1214]; rfl) h_v1213 h_v4 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1214, s52, hinv52, h_v1214⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1212 dropping h_v1213 he_v1214 e_v1214 v1213
              step as ⟨e_v1215, he_v1215⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1215 (by rw [he_v1215]; rfl) h_v1212 h_v1214 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1215, s53, hinv53, h_v1215⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_v1212 h_v1214 he_v1215 e_v1215 v1212 v1214
              ite_done hinv53 hG with (eo_ite_true_rep _ hx_1212 h_v1215)
            · ite_branch hbv_1212
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1216, s50, hinv50, h_v1216⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping
              step as ⟨e_v1217, he_v1217⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1217 (by rw [he_v1217]; rfl) h_v1216 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1217, s51, hinv51, h_v1217⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_v1216 he_v1217 e_v1217 v1216
              ite_done hinv51 hG with (eo_ite_false_rep _ hx_1212 h_v1217)
            · ite_branch hbv_1212
              ite_stuck hinv49 hG with hx_1212)
          store_step with h_ite_v1218 as ⟨v1218, s50, hinv50, h_v1218⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_ite_v1218
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by rfl) hinv50 h64 as ⟨v1219, s51, hinv51, h_v1219⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1218 dropping
          step as ⟨e_v1220, he_v1220⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1220 (by rw [he_v1220]; rfl) h_v1211 h_v1218 h_v1219 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1220, s52, hinv52, h_v1220⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 dropping h_v1211 h_v1218 h_v1219 he_v1220 e_v1220 v1211 v1218 v1219
          step as ⟨e_v1221, he_v1221⟩
          store_step with Store.builtin_spec_len s52 e_v1221 (by rw [he_v1221]; rfl) h_v1220 hinv52 h64 as ⟨v1221, s53, hinv53, h_v1221⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 dropping h_v1220 he_v1221 e_v1221 v1220
          step as ⟨e_v1222, he_v1222⟩
          store_step with Store.builtin_spec_extract s53 e_v1222 (by rw [he_v1222]; rfl) h_v1209 h_v1210 h_v1221 hinv53 h64 as ⟨v1222, s54, hinv54, h_v1222⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1209 h_v1210 h_v1221 he_v1222 e_v1222 v1209 v1210 v1221
          ite_done hinv54 hG with (eo_ite_false_rep _ hx_1175 h_v1222)
        · ite_branch hbv_1175
          ite_stuck hinv43 hG with hx_1175)
      store_step with h_ite_v1223 as ⟨v1223, s44, hinv44, h_v1223⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_ite_v1223
      step as ⟨e_v1224, he_v1224⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1224 (by rw [he_v1224]; rfl) h_v1174 h_v1223 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1224, s45, hinv45, h_v1224⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 dropping h_v1174 h_v1223 he_v1224 e_v1224 v1174 v1223
      store_step with ih.eo__24str_5fflatten s45 v1224 _ hinv45 h64 (hG.rem hrem) h_v1224 as ⟨v1225, s46, hinv46, h_v1225⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 dropping h_v1224 v1224
      step as ⟨e_v1226, he_v1226⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1226 (by rw [he_v1226]; rfl) h_v1173 h_v1225 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1226, s47, hinv47, h_v1226⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1173 h_v1225 he_v1226 e_v1226 v1173 v1225
      ite_done hinv47 hG with (eo_ite_true_rep _ hx_1173 h_v1226)
    · ite_branch hbv_1173
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v1227, s42, hinv42, h_v1227⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping
      have h_ite_v1276 := (show if_132_eo__24eo_5fprog_5fconcat_5fcprop s42 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_132_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s42
        rcases Store.boolean_value_term h_a0 with ⟨hx_1228, hbv_1228⟩ | ⟨hx_1228, hbv_1228⟩ | ⟨hx_1228, hbv_1228⟩
        · ite_branch hbv_1228
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1228, s43, hinv43, h_v1228⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping
          have h_ite_v1235 := (show if_127_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_127_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s43
            rcases Store.boolean_value_term h_a0 with ⟨hx_1229, hbv_1229⟩ | ⟨hx_1229, hbv_1229⟩ | ⟨hx_1229, hbv_1229⟩
            · ite_branch hbv_1229
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1229, s44, hinv44, h_v1229⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1230, s45, hinv45, h_v1230⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 h_v1229 dropping
              step as ⟨e_v1231, he_v1231⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1231 (by rw [he_v1231]; rfl) h_v1230 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1231, s46, hinv46, h_v1231⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 h_v1229 dropping h_v1230 he_v1231 e_v1231 v1230
              step as ⟨e_v1232, he_v1232⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1232 (by rw [he_v1232]; rfl) h_v1229 h_v1231 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1232, s47, hinv47, h_v1232⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping h_v1229 h_v1231 he_v1232 e_v1232 v1229 v1231
              ite_done hinv47 hG with (eo_ite_true_rep _ hx_1229 h_v1232)
            · ite_branch hbv_1229
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1233, s44, hinv44, h_v1233⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping
              step as ⟨e_v1234, he_v1234⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1234 (by rw [he_v1234]; rfl) h_v1233 h_v4 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1234, s45, hinv45, h_v1234⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping h_v1233 he_v1234 e_v1234 v1233
              ite_done hinv45 hG with (eo_ite_false_rep _ hx_1229 h_v1234)
            · ite_branch hbv_1229
              ite_stuck hinv43 hG with hx_1229)
          store_step with h_ite_v1235 as ⟨v1235, s44, hinv44, h_v1235⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping h_ite_v1235
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by rfl) hinv44 h64 as ⟨v1236, s45, hinv45, h_v1236⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 h_v1235 dropping
          step as ⟨e_v1237, he_v1237⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s45 e_v1237 (by rw [he_v1237]; rfl) h_v1228 h_v1235 h_v1236 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1237, s46, hinv46, h_v1237⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1228 h_v1235 h_v1236 he_v1237 e_v1237 v1228 v1235 v1236
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by rfl) hinv46 h64 as ⟨v1238, s47, hinv47, h_v1238⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v1239, s48, hinv48, h_v1239⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping
          have h_ite_v1246 := (show if_128_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v4 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_128_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s48
            rcases Store.boolean_value_term h_a0 with ⟨hx_1240, hbv_1240⟩ | ⟨hx_1240, hbv_1240⟩ | ⟨hx_1240, hbv_1240⟩
            · ite_branch hbv_1240
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1240, s49, hinv49, h_v1240⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1241, s50, hinv50, h_v1241⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 h_v1240 dropping
              step as ⟨e_v1242, he_v1242⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1242 (by rw [he_v1242]; rfl) h_v1241 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1242, s51, hinv51, h_v1242⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 h_v1240 dropping h_v1241 he_v1242 e_v1242 v1241
              step as ⟨e_v1243, he_v1243⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1243 (by rw [he_v1243]; rfl) h_v1240 h_v1242 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1243, s52, hinv52, h_v1243⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_v1240 h_v1242 he_v1243 e_v1243 v1240 v1242
              ite_done hinv52 hG with (eo_ite_true_rep _ hx_1240 h_v1243)
            · ite_branch hbv_1240
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1244, s49, hinv49, h_v1244⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping
              step as ⟨e_v1245, he_v1245⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v1245 (by rw [he_v1245]; rfl) h_v1244 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1245, s50, hinv50, h_v1245⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_v1244 he_v1245 e_v1245 v1244
              ite_done hinv50 hG with (eo_ite_false_rep _ hx_1240 h_v1245)
            · ite_branch hbv_1240
              ite_stuck hinv48 hG with hx_1240)
          store_step with h_ite_v1246 as ⟨v1246, s49, hinv49, h_v1246⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_ite_v1246
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by rfl) hinv49 h64 as ⟨v1247, s50, hinv50, h_v1247⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 h_v1246 dropping
          step as ⟨e_v1248, he_v1248⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1248 (by rw [he_v1248]; rfl) h_v1239 h_v1246 h_v1247 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1248, s51, hinv51, h_v1248⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping h_v1239 h_v1246 h_v1247 he_v1248 e_v1248 v1239 v1246 v1247
          step as ⟨e_v1249, he_v1249⟩
          store_step with Store.builtin_spec_len s51 e_v1249 (by rw [he_v1249]; rfl) h_v1248 hinv51 h64 as ⟨v1249, s52, hinv52, h_v1249⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping h_v1248 he_v1249 e_v1249 v1248
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s52 2#u32 (-2) (by rfl) hinv52 h64 as ⟨v1250, s53, hinv53, h_v1250⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1249 dropping
          step as ⟨e_v1251, he_v1251⟩
          store_step with Store.builtin_spec_add s53 e_v1251 (by rw [he_v1251]; rfl) h_v1249 h_v1250 hinv53 h64 as ⟨v1251, s54, hinv54, h_v1251⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping h_v1249 h_v1250 he_v1251 e_v1251 v1249 v1250
          step as ⟨e_v1252, he_v1252⟩
          store_step with Store.builtin_spec_extract s54 e_v1252 (by rw [he_v1252]; rfl) h_v1237 h_v1238 h_v1251 hinv54 h64 as ⟨v1252, s55, hinv55, h_v1252⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1237 h_v1238 h_v1251 he_v1252 hinv54 e_v1252 s54 v1237 v1238 v1251
          ite_done hinv55 hG with (eo_ite_true_rep _ hx_1228 h_v1252)
        · ite_branch hbv_1228
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1253, s43, hinv43, h_v1253⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping
          have h_ite_v1260 := (show if_129_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_129_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s43
            rcases Store.boolean_value_term h_a0 with ⟨hx_1254, hbv_1254⟩ | ⟨hx_1254, hbv_1254⟩ | ⟨hx_1254, hbv_1254⟩
            · ite_branch hbv_1254
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1254, s44, hinv44, h_v1254⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1255, s45, hinv45, h_v1255⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 h_v1254 dropping
              step as ⟨e_v1256, he_v1256⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1256 (by rw [he_v1256]; rfl) h_v1255 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1256, s46, hinv46, h_v1256⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 h_v1254 dropping h_v1255 he_v1256 e_v1256 v1255
              step as ⟨e_v1257, he_v1257⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1257 (by rw [he_v1257]; rfl) h_v1254 h_v1256 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1257, s47, hinv47, h_v1257⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping h_v1254 h_v1256 he_v1257 e_v1257 v1254 v1256
              ite_done hinv47 hG with (eo_ite_true_rep _ hx_1254 h_v1257)
            · ite_branch hbv_1254
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1258, s44, hinv44, h_v1258⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping
              step as ⟨e_v1259, he_v1259⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1259 (by rw [he_v1259]; rfl) h_v1258 h_v4 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1259, s45, hinv45, h_v1259⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping h_v1258 he_v1259 e_v1259 v1258
              ite_done hinv45 hG with (eo_ite_false_rep _ hx_1254 h_v1259)
            · ite_branch hbv_1254
              ite_stuck hinv43 hG with hx_1254)
          store_step with h_ite_v1260 as ⟨v1260, s44, hinv44, h_v1260⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping h_ite_v1260
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by rfl) hinv44 h64 as ⟨v1261, s45, hinv45, h_v1261⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 h_v1260 dropping
          step as ⟨e_v1262, he_v1262⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s45 e_v1262 (by rw [he_v1262]; rfl) h_v1253 h_v1260 h_v1261 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1262, s46, hinv46, h_v1262⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1253 h_v1260 h_v1261 he_v1262 e_v1262 v1253 v1260 v1261
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s46 1#u32 (1) (by rfl) hinv46 h64 as ⟨v1263, s47, hinv47, h_v1263⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v1264, s48, hinv48, h_v1264⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 dropping
          have h_ite_v1271 := (show if_130_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v4 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_130_eo__24eo_5fprog_5fconcat_5fcprop
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s48
            rcases Store.boolean_value_term h_a0 with ⟨hx_1265, hbv_1265⟩ | ⟨hx_1265, hbv_1265⟩ | ⟨hx_1265, hbv_1265⟩
            · ite_branch hbv_1265
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1265, s49, hinv49, h_v1265⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1266, s50, hinv50, h_v1266⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 h_v1265 dropping
              step as ⟨e_v1267, he_v1267⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1267 (by rw [he_v1267]; rfl) h_v1266 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1267, s51, hinv51, h_v1267⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 h_v1265 dropping h_v1266 he_v1267 e_v1267 v1266
              step as ⟨e_v1268, he_v1268⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1268 (by rw [he_v1268]; rfl) h_v1265 h_v1267 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1268, s52, hinv52, h_v1268⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_v1265 h_v1267 he_v1268 e_v1268 v1265 v1267
              ite_done hinv52 hG with (eo_ite_true_rep _ hx_1265 h_v1268)
            · ite_branch hbv_1265
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1269, s49, hinv49, h_v1269⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping
              step as ⟨e_v1270, he_v1270⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v1270 (by rw [he_v1270]; rfl) h_v1269 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1270, s50, hinv50, h_v1270⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_v1269 he_v1270 e_v1270 v1269
              ite_done hinv50 hG with (eo_ite_false_rep _ hx_1265 h_v1270)
            · ite_branch hbv_1265
              ite_stuck hinv48 hG with hx_1265)
          store_step with h_ite_v1271 as ⟨v1271, s49, hinv49, h_v1271⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_ite_v1271
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by rfl) hinv49 h64 as ⟨v1272, s50, hinv50, h_v1272⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 h_v1271 dropping
          step as ⟨e_v1273, he_v1273⟩
          store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1273 (by rw [he_v1273]; rfl) h_v1264 h_v1271 h_v1272 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1273, s51, hinv51, h_v1273⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 dropping h_v1264 h_v1271 h_v1272 he_v1273 e_v1273 v1264 v1271 v1272
          step as ⟨e_v1274, he_v1274⟩
          store_step with Store.builtin_spec_len s51 e_v1274 (by rw [he_v1274]; rfl) h_v1273 hinv51 h64 as ⟨v1274, s52, hinv52, h_v1274⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 dropping h_v1273 he_v1274 e_v1274 v1273
          step as ⟨e_v1275, he_v1275⟩
          store_step with Store.builtin_spec_extract s52 e_v1275 (by rw [he_v1275]; rfl) h_v1262 h_v1263 h_v1274 hinv52 h64 as ⟨v1275, s53, hinv53, h_v1275⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1262 h_v1263 h_v1274 he_v1275 hinv52 e_v1275 s52 v1262 v1263 v1274
          ite_done hinv53 hG with (eo_ite_false_rep _ hx_1228 h_v1275)
        · ite_branch hbv_1228
          ite_stuck hinv42 hG with hx_1228)
      store_step with h_ite_v1276 as ⟨v1276, s43, hinv43, h_v1276⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_ite_v1276
      step as ⟨e_v1277, he_v1277⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v1277 (by rw [he_v1277]; rfl) h_v1227 h_v1276 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1277, s44, hinv44, h_v1277⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1227 h_v1276 he_v1277 e_v1277 v1227 v1276
      store_step with ih.eo__24str_5fflatten s44 v1277 _ hinv44 h64 (hG.rem hrem) h_v1277 as ⟨v1278, s45, hinv45, h_v1278⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1277 v1277
      ite_done hinv45 hG with (eo_ite_false_rep _ hx_1173 h_v1278)
    · ite_branch hbv_1173
      ite_stuck hinv41 hG with hx_1173)
  store_step with h_ite_v1279 as ⟨v1279, s42, hinv42, h_v1279⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_ite_v1279 hinv41 s41
  have h_ite_v1308 := (show if_136_eo__24eo_5fprog_5fconcat_5fcprop s42 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_136_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s42
    rcases Store.boolean_value_term h_a0 with ⟨hx_1280, hbv_1280⟩ | ⟨hx_1280, hbv_1280⟩ | ⟨hx_1280, hbv_1280⟩
    · ite_branch hbv_1280
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1280, s43, hinv43, h_v1280⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1281, s44, hinv44, h_v1281⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1282, s45, hinv45, h_v1282⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 dropping
      have h_ite_v1289 := (show if_134_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v7 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_134_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s45
        rcases Store.boolean_value_term h_a0 with ⟨hx_1283, hbv_1283⟩ | ⟨hx_1283, hbv_1283⟩ | ⟨hx_1283, hbv_1283⟩
        · ite_branch hbv_1283
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1283, s46, hinv46, h_v1283⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v1284, s47, hinv47, h_v1284⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 h_v1283 dropping
          step as ⟨e_v1285, he_v1285⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v1285 (by rw [he_v1285]; rfl) h_v1284 h_v7 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1285, s48, hinv48, h_v1285⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 h_v1283 dropping h_v1284 he_v1285 e_v1285 v1284
          step as ⟨e_v1286, he_v1286⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v1286 (by rw [he_v1286]; rfl) h_v1283 h_v1285 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1286, s49, hinv49, h_v1286⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping h_v1283 h_v1285 he_v1286 e_v1286 v1283 v1285
          ite_done hinv49 hG with (eo_ite_true_rep _ hx_1283 h_v1286)
        · ite_branch hbv_1283
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1287, s46, hinv46, h_v1287⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping
          step as ⟨e_v1288, he_v1288⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1288 (by rw [he_v1288]; rfl) h_v1287 h_v7 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1288, s47, hinv47, h_v1288⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping h_v1287 he_v1288 e_v1288 v1287
          ite_done hinv47 hG with (eo_ite_false_rep _ hx_1283 h_v1288)
        · ite_branch hbv_1283
          ite_stuck hinv45 hG with hx_1283)
      store_step with h_ite_v1289 as ⟨v1289, s46, hinv46, h_v1289⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping h_ite_v1289
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s46 1#u32 (1) (by rfl) hinv46 h64 as ⟨v1290, s47, hinv47, h_v1290⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 h_v1289 dropping
      step as ⟨e_v1291, he_v1291⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1291 (by rw [he_v1291]; rfl) h_v1282 h_v1289 h_v1290 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1291, s48, hinv48, h_v1291⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 dropping h_v1282 h_v1289 h_v1290 he_v1291 e_v1291 v1282 v1289 v1290
      step as ⟨e_v1292, he_v1292⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v1292 (by rw [he_v1292]; rfl) h_v1281 h_v1291 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1292, s49, hinv49, h_v1292⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 dropping h_v1281 h_v1291 he_v1292 e_v1292 v1281 v1291
      store_step with ih.eo__24str_5fflatten s49 v1292 _ hinv49 h64 (hG.rem hrem) h_v1292 as ⟨v1293, s50, hinv50, h_v1293⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 dropping h_v1292 v1292
      step as ⟨e_v1294, he_v1294⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1294 (by rw [he_v1294]; rfl) h_v1280 h_v1293 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1294, s51, hinv51, h_v1294⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_v1280 h_v1293 he_v1294 hinv50 e_v1294 s50 v1280 v1293
      ite_done hinv51 hG with (eo_ite_true_rep _ hx_1280 h_v1294)
    · ite_branch hbv_1280
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1295, s43, hinv43, h_v1295⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1296, s44, hinv44, h_v1296⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 dropping
      have h_ite_v1303 := (show if_135_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v7 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_135_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s44
        rcases Store.boolean_value_term h_a0 with ⟨hx_1297, hbv_1297⟩ | ⟨hx_1297, hbv_1297⟩ | ⟨hx_1297, hbv_1297⟩
        · ite_branch hbv_1297
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1297, s45, hinv45, h_v1297⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1298, s46, hinv46, h_v1298⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 h_v1297 dropping
          step as ⟨e_v1299, he_v1299⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1299 (by rw [he_v1299]; rfl) h_v1298 h_v7 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1299, s47, hinv47, h_v1299⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 h_v1297 dropping h_v1298 he_v1299 e_v1299 v1298
          step as ⟨e_v1300, he_v1300⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1300 (by rw [he_v1300]; rfl) h_v1297 h_v1299 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1300, s48, hinv48, h_v1300⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping h_v1297 h_v1299 he_v1300 e_v1300 v1297 v1299
          ite_done hinv48 hG with (eo_ite_true_rep _ hx_1297 h_v1300)
        · ite_branch hbv_1297
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1301, s45, hinv45, h_v1301⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping
          step as ⟨e_v1302, he_v1302⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1302 (by rw [he_v1302]; rfl) h_v1301 h_v7 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1302, s46, hinv46, h_v1302⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping h_v1301 he_v1302 e_v1302 v1301
          ite_done hinv46 hG with (eo_ite_false_rep _ hx_1297 h_v1302)
        · ite_branch hbv_1297
          ite_stuck hinv44 hG with hx_1297)
      store_step with h_ite_v1303 as ⟨v1303, s45, hinv45, h_v1303⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping h_ite_v1303
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s45 1#u32 (1) (by rfl) hinv45 h64 as ⟨v1304, s46, hinv46, h_v1304⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 h_v1303 dropping
      step as ⟨e_v1305, he_v1305⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1305 (by rw [he_v1305]; rfl) h_v1296 h_v1303 h_v1304 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1305, s47, hinv47, h_v1305⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 dropping h_v1296 h_v1303 h_v1304 he_v1305 e_v1305 v1296 v1303 v1304
      step as ⟨e_v1306, he_v1306⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v1306 (by rw [he_v1306]; rfl) h_v1295 h_v1305 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1306, s48, hinv48, h_v1306⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_v1295 h_v1305 he_v1306 e_v1306 v1295 v1305
      store_step with ih.eo__24str_5fflatten s48 v1306 _ hinv48 h64 (hG.rem hrem) h_v1306 as ⟨v1307, s49, hinv49, h_v1307⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_v1306 hinv48 s48 v1306
      ite_done hinv49 hG with (eo_ite_false_rep _ hx_1280 h_v1307)
    · ite_branch hbv_1280
      ite_stuck hinv42 hG with hx_1280)
  store_step with h_ite_v1308 as ⟨v1308, s43, hinv43, h_v1308⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_ite_v1308 hinv42 s42
  store_step with ih.eo__24str_5foverlap_5frec s43 v1279 v1308 _ _ hinv43 h64 (hG.rem hrem) h_v1279 h_v1308 as ⟨v1309, s44, hinv44, h_v1309⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1279 h_v1308 hinv43 s43 v1279 v1308
  step as ⟨e_v1310, he_v1310⟩
  store_step with Store.builtin_spec_add s44 e_v1310 (by rw [he_v1310]; rfl) h_v1172 h_v1309 hinv44 h64 as ⟨v1310, s45, hinv45, h_v1310⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 dropping h_v1172 h_v1309 he_v1310 hinv44 e_v1310 s44 v1172 v1309
  store_step with Store.apply_mk_rep s45 v1171 v1310 _ _ hinv45 h64 h_v1171 h_v1310 as ⟨v1311, s46, hinv46, h_v1311⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1171 h_v1310 hinv45 s45 v1171 v1310
  store_step with Store.apply_mk_rep s46 v1157 v1311 _ _ hinv46 h64 h_v1157 h_v1311 as ⟨v1312, s47, hinv47, h_v1312⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 dropping h_v1157 h_v1311 hinv46 s46 v1157 v1311
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_173 n ih s47 v1156 v1312 v24 a0 v4 v7 v1154 v1153 v1152 hinv47 h64 (hG.rem hrem) h_v1156 h_v1312 h_v24 h_a0 h_v4 h_v7 h_v1154 h_v1153 h_v1152 (by ns_tac) hn_v24 hn_a0 hn_v4 hn_v7 unfolding more_173_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v1636, s91, hinv91, h_v1636⟩ growing hG
  tail_done hinv91 hG with h_v1636

set_option maxHeartbeats 2880000 in
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a2 h_v4 h_v6 h_v7 dropping h_a1 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v10, x_v10, h_v10⟩ else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v10 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v14, s2, hinv2, h_v14⟩ growing hG carrying h_a0 h_v4 h_v7 h_v12 h_v13 dropping h_a2 h_v10 h_v6 h_v8 hinv1 s1 v10 v6 v8
  pat_same v12 v14 with h_v12 h_v14 using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v13 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v19 h_v20 dropping h_v12 h_v13 h_v14 h_v16 hinv2 s2 v12 v13 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v23 h_v24 dropping h_v19 h_v20 h_v21 hinv3 s3 v19 v20 v21
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_concat_cprop.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v24 dropping h_v23 h_v25 hinv4 s4 v23 v25
  pat_same v17 v26 with h_v17 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v27, s6, hinv6, h_v27⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v17 h_v26 hinv5 s5 v17 v26
  have h_ite_v34 := (show if_0_eo__24eo_5fprog_5fconcat_5fcprop s6 a0 v7 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_a0 with ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩
    · ite_branch hbv_28
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v28, s7, hinv7, h_v28⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v29, s8, hinv8, h_v29⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v28 dropping
      step as ⟨e_v30, he_v30⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v30 (by rw [he_v30]; rfl) h_v29 h_v7 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v30, s9, hinv9, h_v30⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v28 dropping h_v29 he_v30 e_v30 v29
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s9 e_v31 (by rw [he_v31]; rfl) h_v28 h_v30 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v31, s10, hinv10, h_v31⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_v28 h_v30 he_v31 e_v31 v28 v30
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_28 h_v31)
    · ite_branch hbv_28
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v32, s7, hinv7, h_v32⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping
      step as ⟨e_v33, he_v33⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v33 (by rw [he_v33]; rfl) h_v32 h_v7 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_v32 he_v33 e_v33 v32
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_28 h_v33)
    · ite_branch hbv_28
      ite_stuck hinv6 hG with hx_28)
  store_step with h_ite_v34 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_ite_v34 hinv6 s6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v34 dropping hinv7 s7
  step as ⟨e_v36, he_v36⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s8 e_v36 (by rw [he_v36]; rfl) h_v27 h_v34 h_v35 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v27 h_v34 h_v35 he_v36 hinv8 e_v36 s8 v27 v34 v35
  have h_req_v1639 := (show requires_187_eo__24eo_5fprog_5fconcat_5fcprop s9 v36 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_187_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s9
    req_same v36 v24 with h_v36 h_v24 using hinv9 hG
    req_stuck h_v36 as hq_v36 using hinv9 hG
    store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v36 hinv9 s9 v36
    store_step with Store.apply_rep s10 v37 v24 _ _ hinv10 h64 h_v37 h_v24 (by ns_tac) (by ns_tac) as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v37 hinv10 s10 v37
    have h_ite_v1637 := (show if_186_eo__24eo_5fprog_5fconcat_5fcprop s11 a0 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_186_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s11
      rcases Store.boolean_value_term h_a0 with ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩
      · ite_branch hbv_39
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping
        store_step with CtorSpec.eo__40purify.constant s12 hinv12 h64 as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 dropping
        store_step with CtorSpec.eo_str_2esubstr.constant s13 hinv13 h64 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping
        store_step with Store.apply_rep s14 v41 v24 _ _ hinv14 h64 h_v41 h_v24 (by ns_tac) (by ns_tac) as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping h_v41 v41
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by rfl) hinv15 h64 as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v42 dropping
        store_step with Store.apply_rep s16 v42 v43 _ _ hinv16 h64 h_v42 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping h_v42 h_v43 v42 v43
        store_step with CtorSpec.eo__2d.constant s17 hinv17 h64 as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 dropping
        store_step with CtorSpec.eo_str_2elen.constant s18 hinv18 h64 as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v45 dropping
        store_step with Store.apply_rep s19 v46 v24 _ _ hinv19 h64 h_v46 h_v24 (by ns_tac) (by ns_tac) as ⟨v47, s20, hinv20, h_v47⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v45 dropping h_v46 v46
        store_step with Store.apply_rep s20 v45 v47 _ _ hinv20 h64 h_v45 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s21, hinv21, h_v48⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 dropping h_v45 h_v47 v45 v47
        store_step with CtorSpec.eo_str_2elen.constant s21 hinv21 h64 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 dropping
        store_step with CtorSpec.eo_str_2esubstr.constant s22 hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 dropping
        tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_177 n ih s23 a0 v4 v50 v7 v49 v48 v44 v40 v39 v24 hinv23 h64 (hG.rem hrem) h_a0 h_v4 h_v50 h_v7 h_v49 h_v48 h_v44 h_v40 h_v39 h_v24 hn_a0 hn_v4 hn_v7 (by ns_tac) (by ns_tac) hn_v24 unfolding more_177_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v996, s129, hinv129, h_v996⟩ growing hG
        ite_done hinv129 hG with (eo_ite_true_rep _ hx_39 h_v996)
      · ite_branch hbv_39
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v997, s12, hinv12, h_v997⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping
        store_step with CtorSpec.eo_str_2esubstr.constant s12 hinv12 h64 as ⟨v998, s13, hinv13, h_v998⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v999, s14, hinv14, h_v999⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 dropping
        have h_ite_v1006 := (show if_103_eo__24eo_5fprog_5fconcat_5fcprop s14 a0 v4 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_103_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s14
          rcases Store.boolean_value_term h_a0 with ⟨hx_1000, hbv_1000⟩ | ⟨hx_1000, hbv_1000⟩ | ⟨hx_1000, hbv_1000⟩
          · ite_branch hbv_1000
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v1000, s15, hinv15, h_v1000⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v1001, s16, hinv16, h_v1001⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 h_v1000 dropping
            step as ⟨e_v1002, he_v1002⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s16 e_v1002 (by rw [he_v1002]; rfl) h_v1001 h_v4 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1002, s17, hinv17, h_v1002⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 h_v1000 dropping h_v1001 he_v1002 e_v1002 v1001
            step as ⟨e_v1003, he_v1003⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s17 e_v1003 (by rw [he_v1003]; rfl) h_v1000 h_v1002 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1003, s18, hinv18, h_v1003⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping h_v1000 h_v1002 he_v1003 e_v1003 v1000 v1002
            ite_done hinv18 hG with (eo_ite_true_rep _ hx_1000 h_v1003)
          · ite_branch hbv_1000
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v1004, s15, hinv15, h_v1004⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping
            step as ⟨e_v1005, he_v1005⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s15 e_v1005 (by rw [he_v1005]; rfl) h_v1004 h_v4 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1005, s16, hinv16, h_v1005⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping h_v1004 he_v1005 e_v1005 v1004
            ite_done hinv16 hG with (eo_ite_false_rep _ hx_1000 h_v1005)
          · ite_branch hbv_1000
            ite_stuck hinv14 hG with hx_1000)
        store_step with h_ite_v1006 as ⟨v1006, s15, hinv15, h_v1006⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping h_ite_v1006
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by rfl) hinv15 h64 as ⟨v1007, s16, hinv16, h_v1007⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 h_v1006 dropping hinv15 s15
        step as ⟨e_v1008, he_v1008⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s16 e_v1008 (by rw [he_v1008]; rfl) h_v999 h_v1006 h_v1007 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1008, s17, hinv17, h_v1008⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 dropping h_v1006 h_v1007 h_v999 he_v1008 hinv16 e_v1008 s16 v1006 v1007 v999
        store_step with Store.apply_mk_rep s17 v998 v1008 _ _ hinv17 h64 h_v998 h_v1008 as ⟨v1009, s18, hinv18, h_v1009⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping h_v1008 h_v998 hinv17 s17 v1008 v998
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by rfl) hinv18 h64 as ⟨v1010, s19, hinv19, h_v1010⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1009 dropping hinv18 s18
        store_step with Store.apply_mk_rep s19 v1009 v1010 _ _ hinv19 h64 h_v1009 h_v1010 as ⟨v1011, s20, hinv20, h_v1011⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping h_v1009 h_v1010 hinv19 s19 v1009 v1010
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s20 1#u32 (1) (by rfl) hinv20 h64 as ⟨v1012, s21, hinv21, h_v1012⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 dropping hinv20 s20
        have h_ite_v1119 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1119 n ih s21 a0 v4 hinv21 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
        store_step with h_ite_v1119 as ⟨v1119, s22, hinv22, h_v1119⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_ite_v1119 hinv21 s21
        have h_ite_v1148 := (show if_119_eo__24eo_5fprog_5fconcat_5fcprop s22 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_119_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s22
          rcases Store.boolean_value_term h_a0 with ⟨hx_1120, hbv_1120⟩ | ⟨hx_1120, hbv_1120⟩ | ⟨hx_1120, hbv_1120⟩
          · ite_branch hbv_1120
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1120, s23, hinv23, h_v1120⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1121, s24, hinv24, h_v1121⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1122, s25, hinv25, h_v1122⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 dropping
            have h_ite_v1129 := (show if_117_eo__24eo_5fprog_5fconcat_5fcprop s25 a0 v7 ⦃ r s' => s'.Inv ∧ s25.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_117_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s25
              rcases Store.boolean_value_term h_a0 with ⟨hx_1123, hbv_1123⟩ | ⟨hx_1123, hbv_1123⟩ | ⟨hx_1123, hbv_1123⟩
              · ite_branch hbv_1123
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1123, s26, hinv26, h_v1123⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v1124, s27, hinv27, h_v1124⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 h_v1123 dropping
                step as ⟨e_v1125, he_v1125⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v1125 (by rw [he_v1125]; rfl) h_v1124 h_v7 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1125, s28, hinv28, h_v1125⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 h_v1123 dropping h_v1124 he_v1125 e_v1125 v1124
                step as ⟨e_v1126, he_v1126⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s28 e_v1126 (by rw [he_v1126]; rfl) h_v1123 h_v1125 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1126, s29, hinv29, h_v1126⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping h_v1123 h_v1125 he_v1126 e_v1126 v1123 v1125
                ite_done hinv29 hG with (eo_ite_true_rep _ hx_1123 h_v1126)
              · ite_branch hbv_1123
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1127, s26, hinv26, h_v1127⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping
                step as ⟨e_v1128, he_v1128⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1128 (by rw [he_v1128]; rfl) h_v1127 h_v7 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1128, s27, hinv27, h_v1128⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping h_v1127 he_v1128 e_v1128 v1127
                ite_done hinv27 hG with (eo_ite_false_rep _ hx_1123 h_v1128)
              · ite_branch hbv_1123
                ite_stuck hinv25 hG with hx_1123)
            store_step with h_ite_v1129 as ⟨v1129, s26, hinv26, h_v1129⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping h_ite_v1129
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s26 1#u32 (1) (by rfl) hinv26 h64 as ⟨v1130, s27, hinv27, h_v1130⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 h_v1129 dropping
            step as ⟨e_v1131, he_v1131⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1131 (by rw [he_v1131]; rfl) h_v1122 h_v1129 h_v1130 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1131, s28, hinv28, h_v1131⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 dropping h_v1122 h_v1129 h_v1130 he_v1131 e_v1131 v1122 v1129 v1130
            step as ⟨e_v1132, he_v1132⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s28 e_v1132 (by rw [he_v1132]; rfl) h_v1121 h_v1131 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1132, s29, hinv29, h_v1132⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 dropping h_v1121 h_v1131 he_v1132 e_v1132 v1121 v1131
            store_step with ih.eo__24str_5fflatten s29 v1132 _ hinv29 h64 (hG.rem hrem) h_v1132 as ⟨v1133, s30, hinv30, h_v1133⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 dropping h_v1132 v1132
            step as ⟨e_v1134, he_v1134⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1134 (by rw [he_v1134]; rfl) h_v1120 h_v1133 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1134, s31, hinv31, h_v1134⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_v1120 h_v1133 he_v1134 e_v1134 v1120 v1133
            ite_done hinv31 hG with (eo_ite_true_rep _ hx_1120 h_v1134)
          · ite_branch hbv_1120
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1135, s23, hinv23, h_v1135⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1136, s24, hinv24, h_v1136⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 dropping
            have h_ite_v1143 := (show if_118_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v7 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_118_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s24
              rcases Store.boolean_value_term h_a0 with ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩
              · ite_branch hbv_1137
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1137, s25, hinv25, h_v1137⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1138, s26, hinv26, h_v1138⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 h_v1137 dropping
                step as ⟨e_v1139, he_v1139⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1139 (by rw [he_v1139]; rfl) h_v1138 h_v7 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1139, s27, hinv27, h_v1139⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 h_v1137 dropping h_v1138 he_v1139 e_v1139 v1138
                step as ⟨e_v1140, he_v1140⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1140 (by rw [he_v1140]; rfl) h_v1137 h_v1139 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1140, s28, hinv28, h_v1140⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping h_v1137 h_v1139 he_v1140 e_v1140 v1137 v1139
                ite_done hinv28 hG with (eo_ite_true_rep _ hx_1137 h_v1140)
              · ite_branch hbv_1137
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1141, s25, hinv25, h_v1141⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping
                step as ⟨e_v1142, he_v1142⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1142 (by rw [he_v1142]; rfl) h_v1141 h_v7 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1142, s26, hinv26, h_v1142⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping h_v1141 he_v1142 e_v1142 v1141
                ite_done hinv26 hG with (eo_ite_false_rep _ hx_1137 h_v1142)
              · ite_branch hbv_1137
                ite_stuck hinv24 hG with hx_1137)
            store_step with h_ite_v1143 as ⟨v1143, s25, hinv25, h_v1143⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping h_ite_v1143
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s25 1#u32 (1) (by rfl) hinv25 h64 as ⟨v1144, s26, hinv26, h_v1144⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 h_v1143 dropping
            step as ⟨e_v1145, he_v1145⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1145 (by rw [he_v1145]; rfl) h_v1136 h_v1143 h_v1144 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1145, s27, hinv27, h_v1145⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 dropping h_v1136 h_v1143 h_v1144 he_v1145 e_v1145 v1136 v1143 v1144
            step as ⟨e_v1146, he_v1146⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v1146 (by rw [he_v1146]; rfl) h_v1135 h_v1145 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1146, s28, hinv28, h_v1146⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_v1135 h_v1145 he_v1146 e_v1146 v1135 v1145
            store_step with ih.eo__24str_5fflatten s28 v1146 _ hinv28 h64 (hG.rem hrem) h_v1146 as ⟨v1147, s29, hinv29, h_v1147⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_v1146 v1146
            ite_done hinv29 hG with (eo_ite_false_rep _ hx_1120 h_v1147)
          · ite_branch hbv_1120
            ite_stuck hinv22 hG with hx_1120)
        store_step with h_ite_v1148 as ⟨v1148, s23, hinv23, h_v1148⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_ite_v1148 hinv22 s22
        store_step with ih.eo__24str_5foverlap_5frec s23 v1119 v1148 _ _ hinv23 h64 (hG.rem hrem) h_v1119 h_v1148 as ⟨v1149, s24, hinv24, h_v1149⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_v1119 h_v1148 hinv23 s23 v1119 v1148
        step as ⟨e_v1150, he_v1150⟩
        store_step with Store.builtin_spec_add s24 e_v1150 (by rw [he_v1150]; rfl) h_v1012 h_v1149 hinv24 h64 as ⟨v1150, s25, hinv25, h_v1150⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 dropping h_v1012 h_v1149 he_v1150 hinv24 e_v1150 s24 v1012 v1149
        store_step with Store.apply_mk_rep s25 v1011 v1150 _ _ hinv25 h64 h_v1011 h_v1150 as ⟨v1151, s26, hinv26, h_v1151⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping h_v1011 h_v1150 hinv25 s25 v1011 v1150
        store_step with Store.apply_mk_rep s26 v997 v1151 _ _ hinv26 h64 h_v997 h_v1151 as ⟨v1152, s27, hinv27, h_v1152⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping h_v1151 h_v997 hinv26 s26 v1151 v997
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s27 hinv27 h64 as ⟨v1153, s28, hinv28, h_v1153⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 dropping hinv27 s27
        store_step with CtorSpec.eo__40purify.constant s28 hinv28 h64 as ⟨v1154, s29, hinv29, h_v1154⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 dropping hinv28 s28
        store_step with CtorSpec.eo_str_2esubstr.constant s29 hinv29 h64 as ⟨v1155, s30, hinv30, h_v1155⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 dropping hinv29 s29
        store_step with Store.apply_rep s30 v1155 v24 _ _ hinv30 h64 h_v1155 h_v24 (by ns_tac) (by ns_tac) as ⟨v1156, s31, hinv31, h_v1156⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 dropping h_v1155 hinv30 s30 v1155
        store_step with CtorSpec.eo_str_2elen.constant s31 hinv31 h64 as ⟨v1157, s32, hinv32, h_v1157⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 dropping hinv31 s31
        store_step with CtorSpec.eo_str_2esubstr.constant s32 hinv32 h64 as ⟨v1158, s33, hinv33, h_v1158⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping hinv32 s32
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s33 hinv33 h64 as ⟨v1159, s34, hinv34, h_v1159⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 dropping hinv33 s33
        have h_ite_v1166 := (show if_120_eo__24eo_5fprog_5fconcat_5fcprop s34 a0 v4 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_120_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s34
          rcases Store.boolean_value_term h_a0 with ⟨hx_1160, hbv_1160⟩ | ⟨hx_1160, hbv_1160⟩ | ⟨hx_1160, hbv_1160⟩
          · ite_branch hbv_1160
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v1160, s35, hinv35, h_v1160⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v1161, s36, hinv36, h_v1161⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1160 dropping
            step as ⟨e_v1162, he_v1162⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s36 e_v1162 (by rw [he_v1162]; rfl) h_v1161 h_v4 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1162, s37, hinv37, h_v1162⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1160 dropping h_v1161 he_v1162 e_v1162 v1161
            step as ⟨e_v1163, he_v1163⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s37 e_v1163 (by rw [he_v1163]; rfl) h_v1160 h_v1162 hinv37 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1163, s38, hinv38, h_v1163⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_v1160 h_v1162 he_v1163 hinv37 e_v1163 s37 v1160 v1162
            ite_done hinv38 hG with (eo_ite_true_rep _ hx_1160 h_v1163)
          · ite_branch hbv_1160
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v1164, s35, hinv35, h_v1164⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping
            step as ⟨e_v1165, he_v1165⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s35 e_v1165 (by rw [he_v1165]; rfl) h_v1164 h_v4 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1165, s36, hinv36, h_v1165⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_v1164 he_v1165 e_v1165 v1164
            ite_done hinv36 hG with (eo_ite_false_rep _ hx_1160 h_v1165)
          · ite_branch hbv_1160
            ite_stuck hinv34 hG with hx_1160)
        store_step with h_ite_v1166 as ⟨v1166, s35, hinv35, h_v1166⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_ite_v1166 hinv34 s34
        tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_172 n ih s35 v1159 v1166 v1158 a0 v4 v7 v1157 v1156 v24 v1154 v1153 v1152 hinv35 h64 (hG.rem hrem) h_v1159 h_v1166 h_v1158 h_a0 h_v4 h_v7 h_v1157 h_v1156 h_v24 h_v1154 h_v1153 h_v1152 hn_a0 hn_v4 hn_v7 (by ns_tac) hn_v24 unfolding more_172_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v1636, s91, hinv91, h_v1636⟩ growing hG
        ite_done hinv91 hG with (eo_ite_false_rep _ hx_39 h_v1636)
      · ite_branch hbv_39
        ite_stuck hinv11 hG with hx_39)
    store_step with h_ite_v1637 as ⟨v1637, s12, hinv12, h_v1637⟩ growing hG carrying h_v38 dropping h_ite_v1637 h_v24 h_v4 h_v7 hinv11 s11 v24 v4 v7
    store_step with Store.apply_mk_rep s12 v38 v1637 _ _ hinv12 h64 h_v38 h_v1637 as ⟨v1638, s13, hinv13, h_v1638⟩ growing hG carrying dropping h_v1637 h_v38 hinv12 s12 v1637 v38
    req_done hinv13 hG with h_v1638 using hq_v36)
  store_step with h_req_v1639 as ⟨v1639, s14, hinv14, h_v1639⟩ growing hG carrying dropping h_req_v1639 h_v24 h_v36 h_v4 h_v7 hinv9 s9 v24 v36 v4 v7
  case_done hinv14 hG with h_v1639 in EoCases.__eo_prog_concat_cprop.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7 hn_v12 hn_v13 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24

/-- Case 0 of `$eo_prog_concat_cprop`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 = case_0_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5fconcat_5fcprop case_0_eo__24eo_5fprog_5fconcat_5fcprop
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fconcat_5fcprop_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0

/-- logos's `__eo_prog_concat_cprop` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fconcat_5fcprop.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_concat_cprop x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_concat_cprop
  unfold EoCases.__eo_prog_concat_cprop.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_concat_cprop x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fconcat_5fcprop.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fconcat_5fcprop_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_concat_cprop.case_0

theorem eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fconcat_5fcprop.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fconcat_5fcprop
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fconcat_5fcprop s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_concat_cprop x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fconcat_5fcprop_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
