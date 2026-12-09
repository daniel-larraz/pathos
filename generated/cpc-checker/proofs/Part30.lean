module
public import $PROOFS$.Head
public import $PROOFS$.Part29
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

set_option maxHeartbeats 3120000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_179 (n : Nat) (ih : Specs n) (s47 : Store) (v217 v354 v216 v49 v48 v44 v40 v39 a0 v4 v7 v24 : Term) {x_v217 x_v354 x_v216 x_v48 x_v44 x_a0 x_v4 x_v7 x_v24 : Eo.Term}
    (hinv47 : s47.Inv) (h64 : Platform64) (hrem : s47.remaining ≤ n) (h_v217 : Represents.rep s47 v217 x_v217) (h_v354 : Represents.rep s47 v354 x_v354) (h_v216 : Represents.rep s47 v216 x_v216) (h_v49 : Represents.rep s47 v49 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v48 : Represents.rep s47 v48 x_v48) (h_v44 : Represents.rep s47 v44 x_v44) (h_v40 : Represents.rep s47 v40 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v39 : Represents.rep s47 v39 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_a0 : Represents.rep s47 a0 x_a0) (h_v4 : Represents.rep s47 v4 x_v4) (h_v7 : Represents.rep s47 v7 x_v7) (h_v24 : Represents.rep s47 v24 x_v24) (hn_v217 : x_v217 ≠ Eo.Term.Stuck) (hn_v48 : x_v48 ≠ Eo.Term.Stuck) (hn_v44 : x_v44 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) :
    more_179_eo__24eo_5fprog_5fconcat_5fcprop s47 v217 v354 v216 v49 v48 v44 v40 v39 a0 v4 v7 v24 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply x_v44 (Eo.__eo_mk_apply x_v48 (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply x_v216 (Eo.__eo_add x_v217 x_v354))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_179_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s47
  step as ⟨e_v355, he_v355⟩
  store_step with Store.builtin_spec_add s47 e_v355 (by rw [he_v355]; rfl) h_v217 h_v354 hinv47 h64 as ⟨v355, s48, hinv48, h_v355⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 dropping h_v217 h_v354 he_v355 hinv47 e_v355 s47
  store_step with Store.apply_mk_rep s48 v216 v355 _ _ hinv48 h64 h_v216 h_v355 as ⟨v356, s49, hinv49, h_v356⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v216 h_v355 hinv48 s48 v216 v355
  store_step with Store.apply_mk_rep s49 v49 v356 _ _ hinv49 h64 h_v49 h_v356 as ⟨v357, s50, hinv50, h_v357⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 dropping h_v356 h_v49 hinv49 s49 v356 v49
  store_step with Store.apply_mk_rep s50 v48 v357 _ _ hinv50 h64 h_v48 h_v357 as ⟨v358, s51, hinv51, h_v358⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 dropping h_v357 h_v48 hinv50 s50 v357 v48
  store_step with Store.apply_mk_rep s51 v44 v358 _ _ hinv51 h64 h_v44 h_v358 as ⟨v359, s52, hinv52, h_v359⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 dropping h_v358 h_v44 hinv51 s51 v358 v44
  store_step with Store.apply_mk_rep s52 v40 v359 _ _ hinv52 h64 h_v40 h_v359 as ⟨v360, s53, hinv53, h_v360⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 dropping h_v359 h_v40 hinv52 s52 v359 v40
  store_step with Store.apply_mk_rep s53 v39 v360 _ _ hinv53 h64 h_v39 h_v360 as ⟨v361, s54, hinv54, h_v361⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v360 h_v39 hinv53 s53 v360 v39
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s54 hinv54 h64 as ⟨v362, s55, hinv55, h_v362⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 dropping hinv54 s54
  store_step with CtorSpec.eo_str_2esubstr.constant s55 hinv55 h64 as ⟨v363, s56, hinv56, h_v363⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v364, s57, hinv57, h_v364⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 dropping hinv56 s56
  have h_ite_v371 := (show if_35_eo__24eo_5fprog_5fconcat_5fcprop s57 a0 v4 ⦃ r s' => s'.Inv ∧ s57.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_35_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s57
    rcases Store.boolean_value_term h_a0 with ⟨hx_365, hbv_365⟩ | ⟨hx_365, hbv_365⟩ | ⟨hx_365, hbv_365⟩
    · ite_branch hbv_365
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v365, s58, hinv58, h_v365⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s58 hinv58 h64 as ⟨v366, s59, hinv59, h_v366⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 h_v365 dropping
      step as ⟨e_v367, he_v367⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s59 e_v367 (by rw [he_v367]; rfl) h_v366 h_v4 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v367, s60, hinv60, h_v367⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 h_v365 dropping h_v366 he_v367 e_v367 v366
      step as ⟨e_v368, he_v368⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s60 e_v368 (by rw [he_v368]; rfl) h_v365 h_v367 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v368, s61, hinv61, h_v368⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 dropping h_v365 h_v367 he_v368 e_v368 v365 v367
      ite_done hinv61 hG with (eo_ite_true_rep _ hx_365 h_v368)
    · ite_branch hbv_365
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v369, s58, hinv58, h_v369⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 dropping
      step as ⟨e_v370, he_v370⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s58 e_v370 (by rw [he_v370]; rfl) h_v369 h_v4 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v370, s59, hinv59, h_v370⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 dropping h_v369 he_v370 e_v370 v369
      ite_done hinv59 hG with (eo_ite_false_rep _ hx_365 h_v370)
    · ite_branch hbv_365
      ite_stuck hinv57 hG with hx_365)
  store_step with h_ite_v371 as ⟨v371, s58, hinv58, h_v371⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 dropping h_ite_v371 hinv57 s57
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by rfl) hinv58 h64 as ⟨v372, s59, hinv59, h_v372⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 h_v371 dropping hinv58 s58
  step as ⟨e_v373, he_v373⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s59 e_v373 (by rw [he_v373]; rfl) h_v364 h_v371 h_v372 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v373, s60, hinv60, h_v373⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 dropping h_v364 h_v371 h_v372 he_v373 hinv59 e_v373 s59 v364 v371 v372
  store_step with Store.apply_mk_rep s60 v363 v373 _ _ hinv60 h64 h_v363 h_v373 as ⟨v374, s61, hinv61, h_v374⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping h_v363 h_v373 hinv60 s60 v363 v373
  store_step with CtorSpec.eo__2d.constant s61 hinv61 h64 as ⟨v375, s62, hinv62, h_v375⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 dropping hinv61 s61
  store_step with CtorSpec.eo_str_2elen.constant s62 hinv62 h64 as ⟨v376, s63, hinv63, h_v376⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 dropping hinv62 s62
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v377, s64, hinv64, h_v377⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 dropping hinv63 s63
  have h_ite_v384 := (show if_36_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_36_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s64
    rcases Store.boolean_value_term h_a0 with ⟨hx_378, hbv_378⟩ | ⟨hx_378, hbv_378⟩ | ⟨hx_378, hbv_378⟩
    · ite_branch hbv_378
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v378, s65, hinv65, h_v378⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v379, s66, hinv66, h_v379⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v378 dropping
      step as ⟨e_v380, he_v380⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v380 (by rw [he_v380]; rfl) h_v379 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v380, s67, hinv67, h_v380⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v378 dropping h_v379 he_v380 e_v380 v379
      step as ⟨e_v381, he_v381⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v381 (by rw [he_v381]; rfl) h_v378 h_v380 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v381, s68, hinv68, h_v381⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_v378 h_v380 he_v381 e_v381 v378 v380
      ite_done hinv68 hG with (eo_ite_true_rep _ hx_378 h_v381)
    · ite_branch hbv_378
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v382, s65, hinv65, h_v382⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping
      step as ⟨e_v383, he_v383⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v383 (by rw [he_v383]; rfl) h_v382 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v383, s66, hinv66, h_v383⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_v382 he_v383 e_v383 v382
      ite_done hinv66 hG with (eo_ite_false_rep _ hx_378 h_v383)
    · ite_branch hbv_378
      ite_stuck hinv64 hG with hx_378)
  store_step with h_ite_v384 as ⟨v384, s65, hinv65, h_v384⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_ite_v384 hinv64 s64
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by rfl) hinv65 h64 as ⟨v385, s66, hinv66, h_v385⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v384 dropping hinv65 s65
  step as ⟨e_v386, he_v386⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v386 (by rw [he_v386]; rfl) h_v377 h_v384 h_v385 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v386, s67, hinv67, h_v386⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 dropping h_v377 h_v384 h_v385 he_v386 hinv66 e_v386 s66 v377 v384 v385
  store_step with Store.apply_mk_rep s67 v376 v386 _ _ hinv67 h64 h_v376 h_v386 as ⟨v387, s68, hinv68, h_v387⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 dropping h_v376 h_v386 hinv67 s67 v376 v386
  store_step with Store.apply_mk_rep s68 v375 v387 _ _ hinv68 h64 h_v375 h_v387 as ⟨v388, s69, hinv69, h_v388⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 dropping h_v375 h_v387 hinv68 s68 v375 v387
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s69 1#u32 (1) (by rfl) hinv69 h64 as ⟨v389, s70, hinv70, h_v389⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 dropping hinv69 s69
  have h_ite_v496 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v496 n ih s70 a0 v4 hinv70 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
  store_step with h_ite_v496 as ⟨v496, s71, hinv71, h_v496⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_ite_v496 hinv70 s70
  have h_ite_v525 := (show if_52_eo__24eo_5fprog_5fconcat_5fcprop s71 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s71.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_52_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s71
    rcases Store.boolean_value_term h_a0 with ⟨hx_497, hbv_497⟩ | ⟨hx_497, hbv_497⟩ | ⟨hx_497, hbv_497⟩
    · ite_branch hbv_497
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v497, s72, hinv72, h_v497⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v498, s73, hinv73, h_v498⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v499, s74, hinv74, h_v499⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 dropping
      have h_ite_v506 := (show if_50_eo__24eo_5fprog_5fconcat_5fcprop s74 a0 v7 ⦃ r s' => s'.Inv ∧ s74.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_50_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s74
        rcases Store.boolean_value_term h_a0 with ⟨hx_500, hbv_500⟩ | ⟨hx_500, hbv_500⟩ | ⟨hx_500, hbv_500⟩
        · ite_branch hbv_500
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v500, s75, hinv75, h_v500⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v501, s76, hinv76, h_v501⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 h_v500 dropping
          step as ⟨e_v502, he_v502⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v502 (by rw [he_v502]; rfl) h_v501 h_v7 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v502, s77, hinv77, h_v502⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 h_v500 dropping h_v501 he_v502 e_v502 v501
          step as ⟨e_v503, he_v503⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s77 e_v503 (by rw [he_v503]; rfl) h_v500 h_v502 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v503, s78, hinv78, h_v503⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping h_v500 h_v502 he_v503 e_v503 v500 v502
          ite_done hinv78 hG with (eo_ite_true_rep _ hx_500 h_v503)
        · ite_branch hbv_500
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v504, s75, hinv75, h_v504⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping
          step as ⟨e_v505, he_v505⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v505 (by rw [he_v505]; rfl) h_v504 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v505, s76, hinv76, h_v505⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping h_v504 he_v505 e_v505 v504
          ite_done hinv76 hG with (eo_ite_false_rep _ hx_500 h_v505)
        · ite_branch hbv_500
          ite_stuck hinv74 hG with hx_500)
      store_step with h_ite_v506 as ⟨v506, s75, hinv75, h_v506⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping h_ite_v506
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s75 1#u32 (1) (by rfl) hinv75 h64 as ⟨v507, s76, hinv76, h_v507⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 h_v506 dropping
      step as ⟨e_v508, he_v508⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s76 e_v508 (by rw [he_v508]; rfl) h_v499 h_v506 h_v507 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v508, s77, hinv77, h_v508⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 dropping h_v499 h_v506 h_v507 he_v508 e_v508 v499 v506 v507
      step as ⟨e_v509, he_v509⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s77 e_v509 (by rw [he_v509]; rfl) h_v498 h_v508 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v509, s78, hinv78, h_v509⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 dropping h_v498 h_v508 he_v509 e_v509 v498 v508
      store_step with ih.eo__24str_5fflatten s78 v509 _ hinv78 h64 (hG.rem hrem) h_v509 as ⟨v510, s79, hinv79, h_v510⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 dropping h_v509 v509
      step as ⟨e_v511, he_v511⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s79 e_v511 (by rw [he_v511]; rfl) h_v497 h_v510 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v511, s80, hinv80, h_v511⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_v497 h_v510 he_v511 e_v511 v497 v510
      ite_done hinv80 hG with (eo_ite_true_rep _ hx_497 h_v511)
    · ite_branch hbv_497
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v512, s72, hinv72, h_v512⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v513, s73, hinv73, h_v513⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 dropping
      have h_ite_v520 := (show if_51_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v7 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_51_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s73
        rcases Store.boolean_value_term h_a0 with ⟨hx_514, hbv_514⟩ | ⟨hx_514, hbv_514⟩ | ⟨hx_514, hbv_514⟩
        · ite_branch hbv_514
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v514, s74, hinv74, h_v514⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v515, s75, hinv75, h_v515⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 h_v514 dropping
          step as ⟨e_v516, he_v516⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v516 (by rw [he_v516]; rfl) h_v515 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v516, s76, hinv76, h_v516⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 h_v514 dropping h_v515 he_v516 e_v516 v515
          step as ⟨e_v517, he_v517⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v517 (by rw [he_v517]; rfl) h_v514 h_v516 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v517, s77, hinv77, h_v517⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping h_v514 h_v516 he_v517 e_v517 v514 v516
          ite_done hinv77 hG with (eo_ite_true_rep _ hx_514 h_v517)
        · ite_branch hbv_514
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v518, s74, hinv74, h_v518⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping
          step as ⟨e_v519, he_v519⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v519 (by rw [he_v519]; rfl) h_v518 h_v7 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v519, s75, hinv75, h_v519⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping h_v518 he_v519 e_v519 v518
          ite_done hinv75 hG with (eo_ite_false_rep _ hx_514 h_v519)
        · ite_branch hbv_514
          ite_stuck hinv73 hG with hx_514)
      store_step with h_ite_v520 as ⟨v520, s74, hinv74, h_v520⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping h_ite_v520
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s74 1#u32 (1) (by rfl) hinv74 h64 as ⟨v521, s75, hinv75, h_v521⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 h_v520 dropping
      step as ⟨e_v522, he_v522⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v522 (by rw [he_v522]; rfl) h_v513 h_v520 h_v521 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v522, s76, hinv76, h_v522⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 dropping h_v513 h_v520 h_v521 he_v522 e_v522 v513 v520 v521
      step as ⟨e_v523, he_v523⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v523 (by rw [he_v523]; rfl) h_v512 h_v522 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v523, s77, hinv77, h_v523⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_v512 h_v522 he_v523 e_v523 v512 v522
      store_step with ih.eo__24str_5fflatten s77 v523 _ hinv77 h64 (hG.rem hrem) h_v523 as ⟨v524, s78, hinv78, h_v524⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_v523 v523
      ite_done hinv78 hG with (eo_ite_false_rep _ hx_497 h_v524)
    · ite_branch hbv_497
      ite_stuck hinv71 hG with hx_497)
  store_step with h_ite_v525 as ⟨v525, s72, hinv72, h_v525⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_ite_v525 hinv71 s71
  store_step with ih.eo__24str_5foverlap_5frec s72 v496 v525 _ _ hinv72 h64 (hG.rem hrem) h_v496 h_v525 as ⟨v526, s73, hinv73, h_v526⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_v496 h_v525 hinv72 s72 v496 v525
  step as ⟨e_v527, he_v527⟩
  store_step with Store.builtin_spec_add s73 e_v527 (by rw [he_v527]; rfl) h_v389 h_v526 hinv73 h64 as ⟨v527, s74, hinv74, h_v527⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 dropping h_v389 h_v526 he_v527 hinv73 e_v527 s73 v389 v526
  store_step with Store.apply_mk_rep s74 v388 v527 _ _ hinv74 h64 h_v388 h_v527 as ⟨v528, s75, hinv75, h_v528⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 dropping h_v388 h_v527 hinv74 s74 v388 v527
  store_step with Store.apply_mk_rep s75 v374 v528 _ _ hinv75 h64 h_v374 h_v528 as ⟨v529, s76, hinv76, h_v529⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping h_v374 h_v528 hinv75 s75 v374 v528
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s76 1#u32 (1) (by rfl) hinv76 h64 as ⟨v530, s77, hinv77, h_v530⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 dropping hinv76 s76
  have h_ite_v637 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v637 n ih s77 a0 v4 hinv77 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
  store_step with h_ite_v637 as ⟨v637, s78, hinv78, h_v637⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 dropping h_ite_v637 hinv77 s77
  have h_ite_v666 := (show if_68_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_68_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s78
    rcases Store.boolean_value_term h_a0 with ⟨hx_638, hbv_638⟩ | ⟨hx_638, hbv_638⟩ | ⟨hx_638, hbv_638⟩
    · ite_branch hbv_638
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v638, s79, hinv79, h_v638⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v639, s80, hinv80, h_v639⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v640, s81, hinv81, h_v640⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 dropping
      have h_ite_v647 := (show if_66_eo__24eo_5fprog_5fconcat_5fcprop s81 a0 v7 ⦃ r s' => s'.Inv ∧ s81.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_66_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s81
        rcases Store.boolean_value_term h_a0 with ⟨hx_641, hbv_641⟩ | ⟨hx_641, hbv_641⟩ | ⟨hx_641, hbv_641⟩
        · ite_branch hbv_641
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v641, s82, hinv82, h_v641⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v642, s83, hinv83, h_v642⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 h_v641 dropping
          step as ⟨e_v643, he_v643⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v643 (by rw [he_v643]; rfl) h_v642 h_v7 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v643, s84, hinv84, h_v643⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 h_v641 dropping h_v642 he_v643 e_v643 v642
          step as ⟨e_v644, he_v644⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s84 e_v644 (by rw [he_v644]; rfl) h_v641 h_v643 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v644, s85, hinv85, h_v644⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping h_v641 h_v643 he_v644 e_v644 v641 v643
          ite_done hinv85 hG with (eo_ite_true_rep _ hx_641 h_v644)
        · ite_branch hbv_641
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v645, s82, hinv82, h_v645⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping
          step as ⟨e_v646, he_v646⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v646 (by rw [he_v646]; rfl) h_v645 h_v7 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v646, s83, hinv83, h_v646⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping h_v645 he_v646 e_v646 v645
          ite_done hinv83 hG with (eo_ite_false_rep _ hx_641 h_v646)
        · ite_branch hbv_641
          ite_stuck hinv81 hG with hx_641)
      store_step with h_ite_v647 as ⟨v647, s82, hinv82, h_v647⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping h_ite_v647
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s82 1#u32 (1) (by rfl) hinv82 h64 as ⟨v648, s83, hinv83, h_v648⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 h_v647 dropping
      step as ⟨e_v649, he_v649⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s83 e_v649 (by rw [he_v649]; rfl) h_v640 h_v647 h_v648 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v649, s84, hinv84, h_v649⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 dropping h_v640 h_v647 h_v648 he_v649 e_v649 v640 v647 v648
      step as ⟨e_v650, he_v650⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v650 (by rw [he_v650]; rfl) h_v639 h_v649 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v650, s85, hinv85, h_v650⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 dropping h_v639 h_v649 he_v650 e_v650 v639 v649
      store_step with ih.eo__24str_5fflatten s85 v650 _ hinv85 h64 (hG.rem hrem) h_v650 as ⟨v651, s86, hinv86, h_v651⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 dropping h_v650 v650
      step as ⟨e_v652, he_v652⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s86 e_v652 (by rw [he_v652]; rfl) h_v638 h_v651 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v652, s87, hinv87, h_v652⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_v638 h_v651 he_v652 hinv86 e_v652 s86 v638 v651
      ite_done hinv87 hG with (eo_ite_true_rep _ hx_638 h_v652)
    · ite_branch hbv_638
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v653, s79, hinv79, h_v653⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v654, s80, hinv80, h_v654⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 dropping
      have h_ite_v661 := (show if_67_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v7 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_67_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s80
        rcases Store.boolean_value_term h_a0 with ⟨hx_655, hbv_655⟩ | ⟨hx_655, hbv_655⟩ | ⟨hx_655, hbv_655⟩
        · ite_branch hbv_655
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v655, s81, hinv81, h_v655⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v656, s82, hinv82, h_v656⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 h_v655 dropping
          step as ⟨e_v657, he_v657⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v657 (by rw [he_v657]; rfl) h_v656 h_v7 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v657, s83, hinv83, h_v657⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 h_v655 dropping h_v656 he_v657 e_v657 v656
          step as ⟨e_v658, he_v658⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v658 (by rw [he_v658]; rfl) h_v655 h_v657 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v658, s84, hinv84, h_v658⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping h_v655 h_v657 he_v658 e_v658 v655 v657
          ite_done hinv84 hG with (eo_ite_true_rep _ hx_655 h_v658)
        · ite_branch hbv_655
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v659, s81, hinv81, h_v659⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping
          step as ⟨e_v660, he_v660⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v660 (by rw [he_v660]; rfl) h_v659 h_v7 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v660, s82, hinv82, h_v660⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping h_v659 he_v660 e_v660 v659
          ite_done hinv82 hG with (eo_ite_false_rep _ hx_655 h_v660)
        · ite_branch hbv_655
          ite_stuck hinv80 hG with hx_655)
      store_step with h_ite_v661 as ⟨v661, s81, hinv81, h_v661⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping h_ite_v661
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s81 1#u32 (1) (by rfl) hinv81 h64 as ⟨v662, s82, hinv82, h_v662⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 h_v661 dropping
      step as ⟨e_v663, he_v663⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v663 (by rw [he_v663]; rfl) h_v654 h_v661 h_v662 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v663, s83, hinv83, h_v663⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 dropping h_v654 h_v661 h_v662 he_v663 e_v663 v654 v661 v662
      step as ⟨e_v664, he_v664⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v664 (by rw [he_v664]; rfl) h_v653 h_v663 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v664, s84, hinv84, h_v664⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_v653 h_v663 he_v664 e_v664 v653 v663
      store_step with ih.eo__24str_5fflatten s84 v664 _ hinv84 h64 (hG.rem hrem) h_v664 as ⟨v665, s85, hinv85, h_v665⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_v664 hinv84 s84 v664
      ite_done hinv85 hG with (eo_ite_false_rep _ hx_638 h_v665)
    · ite_branch hbv_638
      ite_stuck hinv78 hG with hx_638)
  store_step with h_ite_v666 as ⟨v666, s79, hinv79, h_v666⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_ite_v666 hinv78 s78
  store_step with ih.eo__24str_5foverlap_5frec s79 v637 v666 _ _ hinv79 h64 (hG.rem hrem) h_v637 h_v666 as ⟨v667, s80, hinv80, h_v667⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 dropping h_v637 h_v666 hinv79 s79 v637 v666
  step as ⟨e_v668, he_v668⟩
  store_step with Store.builtin_spec_add s80 e_v668 (by rw [he_v668]; rfl) h_v530 h_v667 hinv80 h64 as ⟨v668, s81, hinv81, h_v668⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 dropping h_v530 h_v667 he_v668 hinv80 e_v668 s80 v530 v667
  store_step with Store.apply_mk_rep s81 v529 v668 _ _ hinv81 h64 h_v529 h_v668 as ⟨v669, s82, hinv82, h_v669⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping h_v529 h_v668 hinv81 s81 v529 v668
  store_step with Store.apply_mk_rep s82 v362 v669 _ _ hinv82 h64 h_v362 h_v669 as ⟨v670, s83, hinv83, h_v670⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 dropping h_v362 h_v669 hinv82 s82 v362 v669
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_182 n ih s83 v24 a0 v4 v7 v670 v361 hinv83 h64 (hG.rem hrem) h_v24 h_a0 h_v4 h_v7 h_v670 h_v361 hn_v24 hn_a0 hn_v4 hn_v7 unfolding more_182_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v996, s129, hinv129, h_v996⟩ growing hG
  tail_done hinv129 hG with h_v996

set_option maxHeartbeats 2760000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_177 (n : Nat) (ih : Specs n) (s23 : Store) (a0 v4 v50 v7 v49 v48 v44 v40 v39 v24 : Term) {x_a0 x_v4 x_v7 x_v48 x_v44 x_v24 : Eo.Term}
    (hinv23 : s23.Inv) (h64 : Platform64) (hrem : s23.remaining ≤ n) (h_a0 : Represents.rep s23 a0 x_a0) (h_v4 : Represents.rep s23 v4 x_v4) (h_v50 : Represents.rep s23 v50 (Eo.Term.UOp Eo.UserOp.str_substr)) (h_v7 : Represents.rep s23 v7 x_v7) (h_v49 : Represents.rep s23 v49 (Eo.Term.UOp Eo.UserOp.str_len)) (h_v48 : Represents.rep s23 v48 x_v48) (h_v44 : Represents.rep s23 v44 x_v44) (h_v40 : Represents.rep s23 v40 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v39 : Represents.rep s23 v39 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v24 : Represents.rep s23 v24 x_v24) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) (hn_v48 : x_v48 ≠ Eo.Term.Stuck) (hn_v44 : x_v44 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) :
    more_177_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 v4 v50 v7 v49 v48 v44 v40 v39 v24 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply x_v44 (Eo.__eo_mk_apply x_v48 (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_177_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s23
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 dropping hinv23 s23
  have h_ite_v58 := (show if_1_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s24
    rcases Store.boolean_value_term h_a0 with ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩
    · ite_branch hbv_52
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v52 dropping
      step as ⟨e_v54, he_v54⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v54 (by rw [he_v54]; rfl) h_v53 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v52 dropping h_v53 he_v54 e_v54 v53
      step as ⟨e_v55, he_v55⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v55 (by rw [he_v55]; rfl) h_v52 h_v54 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_v52 h_v54 he_v55 e_v55 v52 v54
      ite_done hinv28 hG with (eo_ite_true_rep _ hx_52 h_v55)
    · ite_branch hbv_52
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v56, s25, hinv25, h_v56⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping
      step as ⟨e_v57, he_v57⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v57 (by rw [he_v57]; rfl) h_v56 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s26, hinv26, h_v57⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_v56 he_v57 e_v57 v56
      ite_done hinv26 hG with (eo_ite_false_rep _ hx_52 h_v57)
    · ite_branch hbv_52
      ite_stuck hinv24 hG with hx_52)
  store_step with h_ite_v58 as ⟨v58, s25, hinv25, h_v58⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_ite_v58 hinv24 s24
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by rfl) hinv25 h64 as ⟨v59, s26, hinv26, h_v59⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v58 dropping hinv25 s25
  step as ⟨e_v60, he_v60⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v60 (by rw [he_v60]; rfl) h_v51 h_v58 h_v59 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v60, s27, hinv27, h_v60⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 dropping h_v51 h_v58 h_v59 he_v60 hinv26 e_v60 s26 v51 v58 v59
  store_step with Store.apply_mk_rep s27 v50 v60 _ _ hinv27 h64 h_v50 h_v60 as ⟨v61, s28, hinv28, h_v61⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v50 h_v60 hinv27 s27 v50 v60
  store_step with CtorSpec.eo__2d.constant s28 hinv28 h64 as ⟨v62, s29, hinv29, h_v62⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping hinv28 s28
  store_step with CtorSpec.eo_str_2elen.constant s29 hinv29 h64 as ⟨v63, s30, hinv30, h_v63⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 dropping hinv29 s29
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s30 hinv30 h64 as ⟨v64, s31, hinv31, h_v64⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 dropping hinv30 s30
  have h_ite_v71 := (show if_2_eo__24eo_5fprog_5fconcat_5fcprop s31 a0 v4 ⦃ r s' => s'.Inv ∧ s31.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s31
    rcases Store.boolean_value_term h_a0 with ⟨hx_65, hbv_65⟩ | ⟨hx_65, hbv_65⟩ | ⟨hx_65, hbv_65⟩
    · ite_branch hbv_65
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s31 hinv31 h64 as ⟨v65, s32, hinv32, h_v65⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v66, s33, hinv33, h_v66⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v65 dropping
      step as ⟨e_v67, he_v67⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s33 e_v67 (by rw [he_v67]; rfl) h_v66 h_v4 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v67, s34, hinv34, h_v67⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v65 dropping h_v66 he_v67 e_v67 v66
      step as ⟨e_v68, he_v68⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s34 e_v68 (by rw [he_v68]; rfl) h_v65 h_v67 hinv34 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v68, s35, hinv35, h_v68⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_v65 h_v67 he_v68 e_v68 v65 v67
      ite_done hinv35 hG with (eo_ite_true_rep _ hx_65 h_v68)
    · ite_branch hbv_65
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s31 hinv31 h64 as ⟨v69, s32, hinv32, h_v69⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping
      step as ⟨e_v70, he_v70⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s32 e_v70 (by rw [he_v70]; rfl) h_v69 h_v4 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v70, s33, hinv33, h_v70⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_v69 he_v70 e_v70 v69
      ite_done hinv33 hG with (eo_ite_false_rep _ hx_65 h_v70)
    · ite_branch hbv_65
      ite_stuck hinv31 hG with hx_65)
  store_step with h_ite_v71 as ⟨v71, s32, hinv32, h_v71⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_ite_v71 hinv31 s31
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by rfl) hinv32 h64 as ⟨v72, s33, hinv33, h_v72⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v71 dropping hinv32 s32
  step as ⟨e_v73, he_v73⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s33 e_v73 (by rw [he_v73]; rfl) h_v64 h_v71 h_v72 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v73, s34, hinv34, h_v73⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 dropping h_v64 h_v71 h_v72 he_v73 hinv33 e_v73 s33 v64 v71 v72
  store_step with Store.apply_mk_rep s34 v63 v73 _ _ hinv34 h64 h_v63 h_v73 as ⟨v74, s35, hinv35, h_v74⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 dropping h_v63 h_v73 hinv34 s34 v63 v73
  store_step with Store.apply_mk_rep s35 v62 v74 _ _ hinv35 h64 h_v62 h_v74 as ⟨v75, s36, hinv36, h_v75⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping h_v62 h_v74 hinv35 s35 v62 v74
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s36 1#u32 (1) (by rfl) hinv36 h64 as ⟨v76, s37, hinv37, h_v76⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 dropping hinv36 s36
  have h_ite_v183 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v183 n ih s37 a0 v4 hinv37 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
  store_step with h_ite_v183 as ⟨v183, s38, hinv38, h_v183⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_ite_v183 hinv37 s37
  have h_ite_v212 := (show if_18_eo__24eo_5fprog_5fconcat_5fcprop s38 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s38.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_18_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s38
    rcases Store.boolean_value_term h_a0 with ⟨hx_184, hbv_184⟩ | ⟨hx_184, hbv_184⟩ | ⟨hx_184, hbv_184⟩
    · ite_branch hbv_184
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v184, s39, hinv39, h_v184⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v185, s40, hinv40, h_v185⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v186, s41, hinv41, h_v186⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 dropping
      have h_ite_v193 := (show if_16_eo__24eo_5fprog_5fconcat_5fcprop s41 a0 v7 ⦃ r s' => s'.Inv ∧ s41.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_16_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s41
        rcases Store.boolean_value_term h_a0 with ⟨hx_187, hbv_187⟩ | ⟨hx_187, hbv_187⟩ | ⟨hx_187, hbv_187⟩
        · ite_branch hbv_187
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v187, s42, hinv42, h_v187⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v188, s43, hinv43, h_v188⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 h_v187 dropping
          step as ⟨e_v189, he_v189⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v189 (by rw [he_v189]; rfl) h_v188 h_v7 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v189, s44, hinv44, h_v189⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 h_v187 dropping h_v188 he_v189 e_v189 v188
          step as ⟨e_v190, he_v190⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s44 e_v190 (by rw [he_v190]; rfl) h_v187 h_v189 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v190, s45, hinv45, h_v190⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping h_v187 h_v189 he_v190 e_v190 v187 v189
          ite_done hinv45 hG with (eo_ite_true_rep _ hx_187 h_v190)
        · ite_branch hbv_187
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v191, s42, hinv42, h_v191⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping
          step as ⟨e_v192, he_v192⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v192 (by rw [he_v192]; rfl) h_v191 h_v7 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v192, s43, hinv43, h_v192⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping h_v191 he_v192 e_v192 v191
          ite_done hinv43 hG with (eo_ite_false_rep _ hx_187 h_v192)
        · ite_branch hbv_187
          ite_stuck hinv41 hG with hx_187)
      store_step with h_ite_v193 as ⟨v193, s42, hinv42, h_v193⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping h_ite_v193
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s42 1#u32 (1) (by rfl) hinv42 h64 as ⟨v194, s43, hinv43, h_v194⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 h_v193 dropping
      step as ⟨e_v195, he_v195⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s43 e_v195 (by rw [he_v195]; rfl) h_v186 h_v193 h_v194 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v195, s44, hinv44, h_v195⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 dropping h_v186 h_v193 h_v194 he_v195 e_v195 v186 v193 v194
      step as ⟨e_v196, he_v196⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v196 (by rw [he_v196]; rfl) h_v185 h_v195 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v196, s45, hinv45, h_v196⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 dropping h_v185 h_v195 he_v196 e_v196 v185 v195
      store_step with ih.eo__24str_5fflatten s45 v196 _ hinv45 h64 (hG.rem hrem) h_v196 as ⟨v197, s46, hinv46, h_v197⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 dropping h_v196 v196
      step as ⟨e_v198, he_v198⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v198 (by rw [he_v198]; rfl) h_v184 h_v197 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v198, s47, hinv47, h_v198⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_v184 h_v197 he_v198 e_v198 v184 v197
      ite_done hinv47 hG with (eo_ite_true_rep _ hx_184 h_v198)
    · ite_branch hbv_184
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v199, s39, hinv39, h_v199⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v200, s40, hinv40, h_v200⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 dropping
      have h_ite_v207 := (show if_17_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v7 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_17_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s40
        rcases Store.boolean_value_term h_a0 with ⟨hx_201, hbv_201⟩ | ⟨hx_201, hbv_201⟩ | ⟨hx_201, hbv_201⟩
        · ite_branch hbv_201
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v201, s41, hinv41, h_v201⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v202, s42, hinv42, h_v202⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 h_v201 dropping
          step as ⟨e_v203, he_v203⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v203 (by rw [he_v203]; rfl) h_v202 h_v7 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v203, s43, hinv43, h_v203⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 h_v201 dropping h_v202 he_v203 e_v203 v202
          step as ⟨e_v204, he_v204⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v204 (by rw [he_v204]; rfl) h_v201 h_v203 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v204, s44, hinv44, h_v204⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping h_v201 h_v203 he_v204 e_v204 v201 v203
          ite_done hinv44 hG with (eo_ite_true_rep _ hx_201 h_v204)
        · ite_branch hbv_201
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v205, s41, hinv41, h_v205⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping
          step as ⟨e_v206, he_v206⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v206 (by rw [he_v206]; rfl) h_v205 h_v7 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v206, s42, hinv42, h_v206⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping h_v205 he_v206 e_v206 v205
          ite_done hinv42 hG with (eo_ite_false_rep _ hx_201 h_v206)
        · ite_branch hbv_201
          ite_stuck hinv40 hG with hx_201)
      store_step with h_ite_v207 as ⟨v207, s41, hinv41, h_v207⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping h_ite_v207
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s41 1#u32 (1) (by rfl) hinv41 h64 as ⟨v208, s42, hinv42, h_v208⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 h_v207 dropping
      step as ⟨e_v209, he_v209⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v209 (by rw [he_v209]; rfl) h_v200 h_v207 h_v208 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v209, s43, hinv43, h_v209⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 dropping h_v200 h_v207 h_v208 he_v209 e_v209 v200 v207 v208
      step as ⟨e_v210, he_v210⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v210 (by rw [he_v210]; rfl) h_v199 h_v209 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v210, s44, hinv44, h_v210⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_v199 h_v209 he_v210 e_v210 v199 v209
      store_step with ih.eo__24str_5fflatten s44 v210 _ hinv44 h64 (hG.rem hrem) h_v210 as ⟨v211, s45, hinv45, h_v211⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_v210 v210
      ite_done hinv45 hG with (eo_ite_false_rep _ hx_184 h_v211)
    · ite_branch hbv_184
      ite_stuck hinv38 hG with hx_184)
  store_step with h_ite_v212 as ⟨v212, s39, hinv39, h_v212⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_ite_v212 hinv38 s38
  store_step with ih.eo__24str_5foverlap_5frec s39 v183 v212 _ _ hinv39 h64 (hG.rem hrem) h_v183 h_v212 as ⟨v213, s40, hinv40, h_v213⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_v183 h_v212 hinv39 s39 v183 v212
  step as ⟨e_v214, he_v214⟩
  store_step with Store.builtin_spec_add s40 e_v214 (by rw [he_v214]; rfl) h_v76 h_v213 hinv40 h64 as ⟨v214, s41, hinv41, h_v214⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 dropping h_v213 h_v76 he_v214 hinv40 e_v214 s40 v213 v76
  store_step with Store.apply_mk_rep s41 v75 v214 _ _ hinv41 h64 h_v75 h_v214 as ⟨v215, s42, hinv42, h_v215⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping h_v214 h_v75 hinv41 s41 v214 v75
  store_step with Store.apply_mk_rep s42 v61 v215 _ _ hinv42 h64 h_v61 h_v215 as ⟨v216, s43, hinv43, h_v216⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v215 h_v61 hinv42 s42 v215 v61
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by rfl) hinv43 h64 as ⟨v217, s44, hinv44, h_v217⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 dropping hinv43 s43
  have h_ite_v324 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v324 n ih s44 a0 v4 hinv44 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
  store_step with h_ite_v324 as ⟨v324, s45, hinv45, h_v324⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_ite_v324 hinv44 s44
  have h_ite_v353 := (show if_34_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_34_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s45
    rcases Store.boolean_value_term h_a0 with ⟨hx_325, hbv_325⟩ | ⟨hx_325, hbv_325⟩ | ⟨hx_325, hbv_325⟩
    · ite_branch hbv_325
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v325, s46, hinv46, h_v325⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v326, s47, hinv47, h_v326⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v327, s48, hinv48, h_v327⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 dropping
      have h_ite_v334 := (show if_32_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v7 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_32_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s48
        rcases Store.boolean_value_term h_a0 with ⟨hx_328, hbv_328⟩ | ⟨hx_328, hbv_328⟩ | ⟨hx_328, hbv_328⟩
        · ite_branch hbv_328
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v328, s49, hinv49, h_v328⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v329, s50, hinv50, h_v329⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 h_v328 dropping
          step as ⟨e_v330, he_v330⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v330 (by rw [he_v330]; rfl) h_v329 h_v7 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v330, s51, hinv51, h_v330⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 h_v328 dropping h_v329 he_v330 e_v330 v329
          step as ⟨e_v331, he_v331⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v331 (by rw [he_v331]; rfl) h_v328 h_v330 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v331, s52, hinv52, h_v331⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping h_v328 h_v330 he_v331 e_v331 v328 v330
          ite_done hinv52 hG with (eo_ite_true_rep _ hx_328 h_v331)
        · ite_branch hbv_328
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v332, s49, hinv49, h_v332⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping
          step as ⟨e_v333, he_v333⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v333 (by rw [he_v333]; rfl) h_v332 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v333, s50, hinv50, h_v333⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping h_v332 he_v333 e_v333 v332
          ite_done hinv50 hG with (eo_ite_false_rep _ hx_328 h_v333)
        · ite_branch hbv_328
          ite_stuck hinv48 hG with hx_328)
      store_step with h_ite_v334 as ⟨v334, s49, hinv49, h_v334⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping h_ite_v334
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s49 1#u32 (1) (by rfl) hinv49 h64 as ⟨v335, s50, hinv50, h_v335⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 h_v334 dropping
      step as ⟨e_v336, he_v336⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v336 (by rw [he_v336]; rfl) h_v327 h_v334 h_v335 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v336, s51, hinv51, h_v336⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 dropping h_v327 h_v334 h_v335 he_v336 e_v336 v327 v334 v335
      step as ⟨e_v337, he_v337⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v337 (by rw [he_v337]; rfl) h_v326 h_v336 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v337, s52, hinv52, h_v337⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 dropping h_v326 h_v336 he_v337 e_v337 v326 v336
      store_step with ih.eo__24str_5fflatten s52 v337 _ hinv52 h64 (hG.rem hrem) h_v337 as ⟨v338, s53, hinv53, h_v338⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 dropping h_v337 v337
      step as ⟨e_v339, he_v339⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s53 e_v339 (by rw [he_v339]; rfl) h_v325 h_v338 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v339, s54, hinv54, h_v339⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_v325 h_v338 he_v339 hinv53 e_v339 s53 v325 v338
      ite_done hinv54 hG with (eo_ite_true_rep _ hx_325 h_v339)
    · ite_branch hbv_325
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v340, s46, hinv46, h_v340⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v341, s47, hinv47, h_v341⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 dropping
      have h_ite_v348 := (show if_33_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v7 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_33_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s47
        rcases Store.boolean_value_term h_a0 with ⟨hx_342, hbv_342⟩ | ⟨hx_342, hbv_342⟩ | ⟨hx_342, hbv_342⟩
        · ite_branch hbv_342
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v342, s48, hinv48, h_v342⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v343, s49, hinv49, h_v343⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 h_v342 dropping
          step as ⟨e_v344, he_v344⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v344 (by rw [he_v344]; rfl) h_v343 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v344, s50, hinv50, h_v344⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 h_v342 dropping h_v343 he_v344 e_v344 v343
          step as ⟨e_v345, he_v345⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v345 (by rw [he_v345]; rfl) h_v342 h_v344 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v345, s51, hinv51, h_v345⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping h_v342 h_v344 he_v345 e_v345 v342 v344
          ite_done hinv51 hG with (eo_ite_true_rep _ hx_342 h_v345)
        · ite_branch hbv_342
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v346, s48, hinv48, h_v346⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping
          step as ⟨e_v347, he_v347⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v347 (by rw [he_v347]; rfl) h_v346 h_v7 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v347, s49, hinv49, h_v347⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping h_v346 he_v347 e_v347 v346
          ite_done hinv49 hG with (eo_ite_false_rep _ hx_342 h_v347)
        · ite_branch hbv_342
          ite_stuck hinv47 hG with hx_342)
      store_step with h_ite_v348 as ⟨v348, s48, hinv48, h_v348⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping h_ite_v348
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s48 1#u32 (1) (by rfl) hinv48 h64 as ⟨v349, s49, hinv49, h_v349⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 h_v348 dropping hinv48 s48
      step as ⟨e_v350, he_v350⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v350 (by rw [he_v350]; rfl) h_v341 h_v348 h_v349 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v350, s50, hinv50, h_v350⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 dropping h_v341 h_v348 h_v349 he_v350 hinv49 e_v350 s49 v341 v348 v349
      step as ⟨e_v351, he_v351⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v351 (by rw [he_v351]; rfl) h_v340 h_v350 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v351, s51, hinv51, h_v351⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_v340 h_v350 he_v351 hinv50 e_v351 s50 v340 v350
      store_step with ih.eo__24str_5fflatten s51 v351 _ hinv51 h64 (hG.rem hrem) h_v351 as ⟨v352, s52, hinv52, h_v352⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_v351 hinv51 s51 v351
      ite_done hinv52 hG with (eo_ite_false_rep _ hx_325 h_v352)
    · ite_branch hbv_325
      ite_stuck hinv45 hG with hx_325)
  store_step with h_ite_v353 as ⟨v353, s46, hinv46, h_v353⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_ite_v353 hinv45 s45
  store_step with ih.eo__24str_5foverlap_5frec s46 v324 v353 _ _ hinv46 h64 (hG.rem hrem) h_v324 h_v353 as ⟨v354, s47, hinv47, h_v354⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_v324 h_v353 hinv46 s46 v324 v353
  tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_179 n ih s47 v217 v354 v216 v49 v48 v44 v40 v39 a0 v4 v7 v24 hinv47 h64 (hG.rem hrem) h_v217 h_v354 h_v216 h_v49 h_v48 h_v44 h_v40 h_v39 h_a0 h_v4 h_v7 h_v24 (by ns_tac) (by ns_tac) (by ns_tac) hn_a0 hn_v4 hn_v7 hn_v24 unfolding more_179_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v996, s129, hinv129, h_v996⟩ growing hG
  tail_done hinv129 hG with h_v996

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1119 (n : Nat) (ih : Specs n) (s21 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv21 : s21.Inv) (h64 : Platform64) (hrem : s21.remaining ≤ n) (h_a0 : Represents.rep s21 a0 x_a0) (h_v4 : Represents.rep s21 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_116_eo__24eo_5fprog_5fconcat_5fcprop s21 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_116_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s21
  rcases Store.boolean_value_term h_a0 with ⟨hx_1013, hbv_1013⟩ | ⟨hx_1013, hbv_1013⟩ | ⟨hx_1013, hbv_1013⟩
  · ite_branch hbv_1013
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v1013, s22, hinv22, h_v1013⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1014, s23, hinv23, h_v1014⟩ growing hG carrying h_a0 h_v4 h_v1013 dropping
    have h_ite_v1063 := (show if_109_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_109_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s23
      rcases Store.boolean_value_term h_a0 with ⟨hx_1015, hbv_1015⟩ | ⟨hx_1015, hbv_1015⟩ | ⟨hx_1015, hbv_1015⟩
      · ite_branch hbv_1015
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1015, s24, hinv24, h_v1015⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping
        have h_ite_v1022 := (show if_104_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_104_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s24
          rcases Store.boolean_value_term h_a0 with ⟨hx_1016, hbv_1016⟩ | ⟨hx_1016, hbv_1016⟩ | ⟨hx_1016, hbv_1016⟩
          · ite_branch hbv_1016
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1016, s25, hinv25, h_v1016⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1017, s26, hinv26, h_v1017⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 h_v1016 dropping
            step as ⟨e_v1018, he_v1018⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1018 (by rw [he_v1018]; rfl) h_v1017 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1018, s27, hinv27, h_v1018⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 h_v1016 dropping h_v1017 he_v1018 e_v1018 v1017
            step as ⟨e_v1019, he_v1019⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1019 (by rw [he_v1019]; rfl) h_v1016 h_v1018 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1019, s28, hinv28, h_v1019⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 dropping h_v1016 h_v1018 he_v1019 e_v1019 v1016 v1018
            ite_done hinv28 hG with (eo_ite_true_rep _ hx_1016 h_v1019)
          · ite_branch hbv_1016
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1020, s25, hinv25, h_v1020⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 dropping
            step as ⟨e_v1021, he_v1021⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1021 (by rw [he_v1021]; rfl) h_v1020 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1021, s26, hinv26, h_v1021⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 dropping h_v1020 he_v1021 e_v1021 v1020
            ite_done hinv26 hG with (eo_ite_false_rep _ hx_1016 h_v1021)
          · ite_branch hbv_1016
            ite_stuck hinv24 hG with hx_1016)
        store_step with h_ite_v1022 as ⟨v1022, s25, hinv25, h_v1022⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 dropping h_ite_v1022
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by rfl) hinv25 h64 as ⟨v1023, s26, hinv26, h_v1023⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 h_v1022 dropping
        step as ⟨e_v1024, he_v1024⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1024 (by rw [he_v1024]; rfl) h_v1015 h_v1022 h_v1023 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1024, s27, hinv27, h_v1024⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_v1015 h_v1022 h_v1023 he_v1024 e_v1024 v1015 v1022 v1023
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v1025, s28, hinv28, h_v1025⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v1026, s29, hinv29, h_v1026⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 dropping
        have h_ite_v1033 := (show if_105_eo__24eo_5fprog_5fconcat_5fcprop s29 a0 v4 ⦃ r s' => s'.Inv ∧ s29.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_105_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s29
          rcases Store.boolean_value_term h_a0 with ⟨hx_1027, hbv_1027⟩ | ⟨hx_1027, hbv_1027⟩ | ⟨hx_1027, hbv_1027⟩
          · ite_branch hbv_1027
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v1027, s30, hinv30, h_v1027⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s30 hinv30 h64 as ⟨v1028, s31, hinv31, h_v1028⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1027 dropping
            step as ⟨e_v1029, he_v1029⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s31 e_v1029 (by rw [he_v1029]; rfl) h_v1028 h_v4 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1029, s32, hinv32, h_v1029⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1027 dropping h_v1028 he_v1029 e_v1029 v1028
            step as ⟨e_v1030, he_v1030⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s32 e_v1030 (by rw [he_v1030]; rfl) h_v1027 h_v1029 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1030, s33, hinv33, h_v1030⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping h_v1027 h_v1029 he_v1030 e_v1030 v1027 v1029
            ite_done hinv33 hG with (eo_ite_true_rep _ hx_1027 h_v1030)
          · ite_branch hbv_1027
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v1031, s30, hinv30, h_v1031⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping
            step as ⟨e_v1032, he_v1032⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1032 (by rw [he_v1032]; rfl) h_v1031 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1032, s31, hinv31, h_v1032⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping h_v1031 he_v1032 e_v1032 v1031
            ite_done hinv31 hG with (eo_ite_false_rep _ hx_1027 h_v1032)
          · ite_branch hbv_1027
            ite_stuck hinv29 hG with hx_1027)
        store_step with h_ite_v1033 as ⟨v1033, s30, hinv30, h_v1033⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping h_ite_v1033
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v1034, s31, hinv31, h_v1034⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1033 dropping
        step as ⟨e_v1035, he_v1035⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1035 (by rw [he_v1035]; rfl) h_v1026 h_v1033 h_v1034 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1035, s32, hinv32, h_v1035⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1026 h_v1033 h_v1034 he_v1035 e_v1035 v1026 v1033 v1034
        step as ⟨e_v1036, he_v1036⟩
        store_step with Store.builtin_spec_len s32 e_v1036 (by rw [he_v1036]; rfl) h_v1035 hinv32 h64 as ⟨v1036, s33, hinv33, h_v1036⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1035 he_v1036 e_v1036 v1035
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s33 2#u32 (-2) (by rfl) hinv33 h64 as ⟨v1037, s34, hinv34, h_v1037⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1036 dropping
        step as ⟨e_v1038, he_v1038⟩
        store_step with Store.builtin_spec_add s34 e_v1038 (by rw [he_v1038]; rfl) h_v1036 h_v1037 hinv34 h64 as ⟨v1038, s35, hinv35, h_v1038⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1036 h_v1037 he_v1038 e_v1038 v1036 v1037
        step as ⟨e_v1039, he_v1039⟩
        store_step with Store.builtin_spec_extract s35 e_v1039 (by rw [he_v1039]; rfl) h_v1024 h_v1025 h_v1038 hinv35 h64 as ⟨v1039, s36, hinv36, h_v1039⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_v1024 h_v1025 h_v1038 he_v1039 e_v1039 v1024 v1025 v1038
        ite_done hinv36 hG with (eo_ite_true_rep _ hx_1015 h_v1039)
      · ite_branch hbv_1015
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1040, s24, hinv24, h_v1040⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping
        have h_ite_v1047 := (show if_106_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_106_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s24
          rcases Store.boolean_value_term h_a0 with ⟨hx_1041, hbv_1041⟩ | ⟨hx_1041, hbv_1041⟩ | ⟨hx_1041, hbv_1041⟩
          · ite_branch hbv_1041
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1041, s25, hinv25, h_v1041⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1042, s26, hinv26, h_v1042⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 h_v1041 dropping
            step as ⟨e_v1043, he_v1043⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1043 (by rw [he_v1043]; rfl) h_v1042 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1043, s27, hinv27, h_v1043⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 h_v1041 dropping h_v1042 he_v1043 e_v1043 v1042
            step as ⟨e_v1044, he_v1044⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1044 (by rw [he_v1044]; rfl) h_v1041 h_v1043 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1044, s28, hinv28, h_v1044⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 dropping h_v1041 h_v1043 he_v1044 e_v1044 v1041 v1043
            ite_done hinv28 hG with (eo_ite_true_rep _ hx_1041 h_v1044)
          · ite_branch hbv_1041
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1045, s25, hinv25, h_v1045⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 dropping
            step as ⟨e_v1046, he_v1046⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1046 (by rw [he_v1046]; rfl) h_v1045 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1046, s26, hinv26, h_v1046⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 dropping h_v1045 he_v1046 e_v1046 v1045
            ite_done hinv26 hG with (eo_ite_false_rep _ hx_1041 h_v1046)
          · ite_branch hbv_1041
            ite_stuck hinv24 hG with hx_1041)
        store_step with h_ite_v1047 as ⟨v1047, s25, hinv25, h_v1047⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 dropping h_ite_v1047
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by rfl) hinv25 h64 as ⟨v1048, s26, hinv26, h_v1048⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 h_v1047 dropping
        step as ⟨e_v1049, he_v1049⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1049 (by rw [he_v1049]; rfl) h_v1040 h_v1047 h_v1048 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1049, s27, hinv27, h_v1049⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_v1040 h_v1047 h_v1048 he_v1049 e_v1049 v1040 v1047 v1048
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s27 1#u32 (1) (by rfl) hinv27 h64 as ⟨v1050, s28, hinv28, h_v1050⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v1051, s29, hinv29, h_v1051⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 dropping
        have h_ite_v1058 := (show if_107_eo__24eo_5fprog_5fconcat_5fcprop s29 a0 v4 ⦃ r s' => s'.Inv ∧ s29.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_107_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s29
          rcases Store.boolean_value_term h_a0 with ⟨hx_1052, hbv_1052⟩ | ⟨hx_1052, hbv_1052⟩ | ⟨hx_1052, hbv_1052⟩
          · ite_branch hbv_1052
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v1052, s30, hinv30, h_v1052⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s30 hinv30 h64 as ⟨v1053, s31, hinv31, h_v1053⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1052 dropping
            step as ⟨e_v1054, he_v1054⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s31 e_v1054 (by rw [he_v1054]; rfl) h_v1053 h_v4 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1054, s32, hinv32, h_v1054⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1052 dropping h_v1053 he_v1054 e_v1054 v1053
            step as ⟨e_v1055, he_v1055⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s32 e_v1055 (by rw [he_v1055]; rfl) h_v1052 h_v1054 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1055, s33, hinv33, h_v1055⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping h_v1052 h_v1054 he_v1055 e_v1055 v1052 v1054
            ite_done hinv33 hG with (eo_ite_true_rep _ hx_1052 h_v1055)
          · ite_branch hbv_1052
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v1056, s30, hinv30, h_v1056⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping
            step as ⟨e_v1057, he_v1057⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1057 (by rw [he_v1057]; rfl) h_v1056 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1057, s31, hinv31, h_v1057⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping h_v1056 he_v1057 e_v1057 v1056
            ite_done hinv31 hG with (eo_ite_false_rep _ hx_1052 h_v1057)
          · ite_branch hbv_1052
            ite_stuck hinv29 hG with hx_1052)
        store_step with h_ite_v1058 as ⟨v1058, s30, hinv30, h_v1058⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping h_ite_v1058
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v1059, s31, hinv31, h_v1059⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1058 dropping
        step as ⟨e_v1060, he_v1060⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1060 (by rw [he_v1060]; rfl) h_v1051 h_v1058 h_v1059 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1060, s32, hinv32, h_v1060⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 dropping h_v1051 h_v1058 h_v1059 he_v1060 e_v1060 v1051 v1058 v1059
        step as ⟨e_v1061, he_v1061⟩
        store_step with Store.builtin_spec_len s32 e_v1061 (by rw [he_v1061]; rfl) h_v1060 hinv32 h64 as ⟨v1061, s33, hinv33, h_v1061⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 dropping h_v1060 he_v1061 e_v1061 v1060
        step as ⟨e_v1062, he_v1062⟩
        store_step with Store.builtin_spec_extract s33 e_v1062 (by rw [he_v1062]; rfl) h_v1049 h_v1050 h_v1061 hinv33 h64 as ⟨v1062, s34, hinv34, h_v1062⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_v1049 h_v1050 h_v1061 he_v1062 e_v1062 v1049 v1050 v1061
        ite_done hinv34 hG with (eo_ite_false_rep _ hx_1015 h_v1062)
      · ite_branch hbv_1015
        ite_stuck hinv23 hG with hx_1015)
    store_step with h_ite_v1063 as ⟨v1063, s24, hinv24, h_v1063⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_ite_v1063
    step as ⟨e_v1064, he_v1064⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v1064 (by rw [he_v1064]; rfl) h_v1014 h_v1063 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1064, s25, hinv25, h_v1064⟩ growing hG carrying h_a0 h_v4 h_v1013 dropping h_v1014 h_v1063 he_v1064 e_v1064 v1014 v1063
    store_step with ih.eo__24str_5fflatten s25 v1064 _ hinv25 h64 (hG.rem hrem) h_v1064 as ⟨v1065, s26, hinv26, h_v1065⟩ growing hG carrying h_a0 h_v4 h_v1013 dropping h_v1064 v1064
    step as ⟨e_v1066, he_v1066⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1066 (by rw [he_v1066]; rfl) h_v1013 h_v1065 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1066, s27, hinv27, h_v1066⟩ growing hG carrying h_a0 h_v4 dropping h_v1013 h_v1065 he_v1066 e_v1066 v1013 v1065
    ite_done hinv27 hG with (eo_ite_true_rep _ hx_1013 h_v1066)
  · ite_branch hbv_1013
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v1067, s22, hinv22, h_v1067⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v1116 := (show if_115_eo__24eo_5fprog_5fconcat_5fcprop s22 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_115_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s22
      rcases Store.boolean_value_term h_a0 with ⟨hx_1068, hbv_1068⟩ | ⟨hx_1068, hbv_1068⟩ | ⟨hx_1068, hbv_1068⟩
      · ite_branch hbv_1068
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1068, s23, hinv23, h_v1068⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping
        have h_ite_v1075 := (show if_110_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 v4 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_110_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s23
          rcases Store.boolean_value_term h_a0 with ⟨hx_1069, hbv_1069⟩ | ⟨hx_1069, hbv_1069⟩ | ⟨hx_1069, hbv_1069⟩
          · ite_branch hbv_1069
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1069, s24, hinv24, h_v1069⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1070, s25, hinv25, h_v1070⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 h_v1069 dropping
            step as ⟨e_v1071, he_v1071⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1071 (by rw [he_v1071]; rfl) h_v1070 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1071, s26, hinv26, h_v1071⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 h_v1069 dropping h_v1070 he_v1071 e_v1071 v1070
            step as ⟨e_v1072, he_v1072⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1072 (by rw [he_v1072]; rfl) h_v1069 h_v1071 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1072, s27, hinv27, h_v1072⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 dropping h_v1069 h_v1071 he_v1072 e_v1072 v1069 v1071
            ite_done hinv27 hG with (eo_ite_true_rep _ hx_1069 h_v1072)
          · ite_branch hbv_1069
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1073, s24, hinv24, h_v1073⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 dropping
            step as ⟨e_v1074, he_v1074⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v1074 (by rw [he_v1074]; rfl) h_v1073 h_v4 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1074, s25, hinv25, h_v1074⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 dropping h_v1073 he_v1074 e_v1074 v1073
            ite_done hinv25 hG with (eo_ite_false_rep _ hx_1069 h_v1074)
          · ite_branch hbv_1069
            ite_stuck hinv23 hG with hx_1069)
        store_step with h_ite_v1075 as ⟨v1075, s24, hinv24, h_v1075⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 dropping h_ite_v1075
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v1076, s25, hinv25, h_v1076⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 h_v1075 dropping
        step as ⟨e_v1077, he_v1077⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s25 e_v1077 (by rw [he_v1077]; rfl) h_v1068 h_v1075 h_v1076 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1077, s26, hinv26, h_v1077⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping h_v1068 h_v1075 h_v1076 he_v1077 e_v1077 v1068 v1075 v1076
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s26 0#u32 (0) (by rfl) hinv26 h64 as ⟨v1078, s27, hinv27, h_v1078⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s27 hinv27 h64 as ⟨v1079, s28, hinv28, h_v1079⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 dropping
        have h_ite_v1086 := (show if_111_eo__24eo_5fprog_5fconcat_5fcprop s28 a0 v4 ⦃ r s' => s'.Inv ∧ s28.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_111_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s28
          rcases Store.boolean_value_term h_a0 with ⟨hx_1080, hbv_1080⟩ | ⟨hx_1080, hbv_1080⟩ | ⟨hx_1080, hbv_1080⟩
          · ite_branch hbv_1080
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v1080, s29, hinv29, h_v1080⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v1081, s30, hinv30, h_v1081⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 h_v1080 dropping
            step as ⟨e_v1082, he_v1082⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1082 (by rw [he_v1082]; rfl) h_v1081 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1082, s31, hinv31, h_v1082⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 h_v1080 dropping h_v1081 he_v1082 e_v1082 v1081
            step as ⟨e_v1083, he_v1083⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1083 (by rw [he_v1083]; rfl) h_v1080 h_v1082 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1083, s32, hinv32, h_v1083⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 dropping h_v1080 h_v1082 he_v1083 e_v1083 v1080 v1082
            ite_done hinv32 hG with (eo_ite_true_rep _ hx_1080 h_v1083)
          · ite_branch hbv_1080
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v1084, s29, hinv29, h_v1084⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 dropping
            step as ⟨e_v1085, he_v1085⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s29 e_v1085 (by rw [he_v1085]; rfl) h_v1084 h_v4 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1085, s30, hinv30, h_v1085⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 dropping h_v1084 he_v1085 e_v1085 v1084
            ite_done hinv30 hG with (eo_ite_false_rep _ hx_1080 h_v1085)
          · ite_branch hbv_1080
            ite_stuck hinv28 hG with hx_1080)
        store_step with h_ite_v1086 as ⟨v1086, s29, hinv29, h_v1086⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 dropping h_ite_v1086
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by rfl) hinv29 h64 as ⟨v1087, s30, hinv30, h_v1087⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 h_v1086 dropping
        step as ⟨e_v1088, he_v1088⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1088 (by rw [he_v1088]; rfl) h_v1079 h_v1086 h_v1087 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1088, s31, hinv31, h_v1088⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 dropping h_v1079 h_v1086 h_v1087 he_v1088 e_v1088 v1079 v1086 v1087
        step as ⟨e_v1089, he_v1089⟩
        store_step with Store.builtin_spec_len s31 e_v1089 (by rw [he_v1089]; rfl) h_v1088 hinv31 h64 as ⟨v1089, s32, hinv32, h_v1089⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 dropping h_v1088 he_v1089 e_v1089 v1088
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s32 2#u32 (-2) (by rfl) hinv32 h64 as ⟨v1090, s33, hinv33, h_v1090⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1089 dropping
        step as ⟨e_v1091, he_v1091⟩
        store_step with Store.builtin_spec_add s33 e_v1091 (by rw [he_v1091]; rfl) h_v1089 h_v1090 hinv33 h64 as ⟨v1091, s34, hinv34, h_v1091⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 dropping h_v1089 h_v1090 he_v1091 e_v1091 v1089 v1090
        step as ⟨e_v1092, he_v1092⟩
        store_step with Store.builtin_spec_extract s34 e_v1092 (by rw [he_v1092]; rfl) h_v1077 h_v1078 h_v1091 hinv34 h64 as ⟨v1092, s35, hinv35, h_v1092⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping h_v1077 h_v1078 h_v1091 he_v1092 hinv34 e_v1092 s34 v1077 v1078 v1091
        ite_done hinv35 hG with (eo_ite_true_rep _ hx_1068 h_v1092)
      · ite_branch hbv_1068
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1093, s23, hinv23, h_v1093⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping
        have h_ite_v1100 := (show if_112_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 v4 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_112_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s23
          rcases Store.boolean_value_term h_a0 with ⟨hx_1094, hbv_1094⟩ | ⟨hx_1094, hbv_1094⟩ | ⟨hx_1094, hbv_1094⟩
          · ite_branch hbv_1094
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1094, s24, hinv24, h_v1094⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1095, s25, hinv25, h_v1095⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 h_v1094 dropping
            step as ⟨e_v1096, he_v1096⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1096 (by rw [he_v1096]; rfl) h_v1095 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1096, s26, hinv26, h_v1096⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 h_v1094 dropping h_v1095 he_v1096 e_v1096 v1095
            step as ⟨e_v1097, he_v1097⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1097 (by rw [he_v1097]; rfl) h_v1094 h_v1096 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1097, s27, hinv27, h_v1097⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 dropping h_v1094 h_v1096 he_v1097 e_v1097 v1094 v1096
            ite_done hinv27 hG with (eo_ite_true_rep _ hx_1094 h_v1097)
          · ite_branch hbv_1094
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1098, s24, hinv24, h_v1098⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 dropping
            step as ⟨e_v1099, he_v1099⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v1099 (by rw [he_v1099]; rfl) h_v1098 h_v4 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1099, s25, hinv25, h_v1099⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 dropping h_v1098 he_v1099 e_v1099 v1098
            ite_done hinv25 hG with (eo_ite_false_rep _ hx_1094 h_v1099)
          · ite_branch hbv_1094
            ite_stuck hinv23 hG with hx_1094)
        store_step with h_ite_v1100 as ⟨v1100, s24, hinv24, h_v1100⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 dropping h_ite_v1100
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v1101, s25, hinv25, h_v1101⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 h_v1100 dropping
        step as ⟨e_v1102, he_v1102⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s25 e_v1102 (by rw [he_v1102]; rfl) h_v1093 h_v1100 h_v1101 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1102, s26, hinv26, h_v1102⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping h_v1093 h_v1100 h_v1101 he_v1102 e_v1102 v1093 v1100 v1101
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s26 1#u32 (1) (by rfl) hinv26 h64 as ⟨v1103, s27, hinv27, h_v1103⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1102 dropping hinv26 s26
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s27 hinv27 h64 as ⟨v1104, s28, hinv28, h_v1104⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1102 h_v1103 dropping hinv27 s27
        have h_ite_v1111 := (show if_113_eo__24eo_5fprog_5fconcat_5fcprop s28 a0 v4 ⦃ r s' => s'.Inv ∧ s28.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_113_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s28
          rcases Store.boolean_value_term h_a0 with ⟨hx_1105, hbv_1105⟩ | ⟨hx_1105, hbv_1105⟩ | ⟨hx_1105, hbv_1105⟩
          · ite_branch hbv_1105
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v1105, s29, hinv29, h_v1105⟩ growing hG carrying h_v4 h_v1067 h_v1102 h_v1103 h_v1104 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v1106, s30, hinv30, h_v1106⟩ growing hG carrying h_v4 h_v1067 h_v1102 h_v1103 h_v1104 h_v1105 dropping
            step as ⟨e_v1107, he_v1107⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1107 (by rw [he_v1107]; rfl) h_v1106 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1107, s31, hinv31, h_v1107⟩ growing hG carrying h_v4 h_v1067 h_v1102 h_v1103 h_v1104 h_v1105 dropping h_v1106 he_v1107 e_v1107 v1106
            step as ⟨e_v1108, he_v1108⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1108 (by rw [he_v1108]; rfl) h_v1105 h_v1107 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1108, s32, hinv32, h_v1108⟩ growing hG carrying h_v4 h_v1067 h_v1102 h_v1103 h_v1104 dropping h_v1105 h_v1107 he_v1108 e_v1108 v1105 v1107
            ite_done hinv32 hG with (eo_ite_true_rep _ hx_1105 h_v1108)
          · ite_branch hbv_1105
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v1109, s29, hinv29, h_v1109⟩ growing hG carrying h_v4 h_v1067 h_v1102 h_v1103 h_v1104 dropping h_a0
            step as ⟨e_v1110, he_v1110⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s29 e_v1110 (by rw [he_v1110]; rfl) h_v1109 h_v4 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1110, s30, hinv30, h_v1110⟩ growing hG carrying h_v1067 h_v1102 h_v1103 h_v1104 dropping h_v1109 h_v4 he_v1110 e_v1110 v1109 v4
            ite_done hinv30 hG with (eo_ite_false_rep _ hx_1105 h_v1110)
          · ite_branch hbv_1105
            ite_stuck hinv28 hG with hx_1105)
        store_step with h_ite_v1111 as ⟨v1111, s29, hinv29, h_v1111⟩ growing hG carrying h_v1067 h_v1102 h_v1103 h_v1104 dropping h_a0 h_ite_v1111 hinv28 s28 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by rfl) hinv29 h64 as ⟨v1112, s30, hinv30, h_v1112⟩ growing hG carrying h_v1067 h_v1102 h_v1103 h_v1104 h_v1111 dropping hinv29 s29
        step as ⟨e_v1113, he_v1113⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1113 (by rw [he_v1113]; rfl) h_v1104 h_v1111 h_v1112 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1113, s31, hinv31, h_v1113⟩ growing hG carrying h_v1067 h_v1102 h_v1103 dropping h_v1104 h_v1111 h_v1112 he_v1113 hinv30 e_v1113 s30 v1104 v1111 v1112
        step as ⟨e_v1114, he_v1114⟩
        store_step with Store.builtin_spec_len s31 e_v1114 (by rw [he_v1114]; rfl) h_v1113 hinv31 h64 as ⟨v1114, s32, hinv32, h_v1114⟩ growing hG carrying h_v1067 h_v1102 h_v1103 dropping h_v1113 he_v1114 hinv31 e_v1114 s31 v1113
        step as ⟨e_v1115, he_v1115⟩
        store_step with Store.builtin_spec_extract s32 e_v1115 (by rw [he_v1115]; rfl) h_v1102 h_v1103 h_v1114 hinv32 h64 as ⟨v1115, s33, hinv33, h_v1115⟩ growing hG carrying h_v1067 dropping h_v1102 h_v1103 h_v1114 he_v1115 hinv32 e_v1115 s32 v1102 v1103 v1114
        ite_done hinv33 hG with (eo_ite_false_rep _ hx_1068 h_v1115)
      · ite_branch hbv_1068
        ite_stuck hinv22 hG with hx_1068)
    store_step with h_ite_v1116 as ⟨v1116, s23, hinv23, h_v1116⟩ growing hG carrying h_v1067 dropping h_a0 h_ite_v1116 hinv22 s22 v4
    step as ⟨e_v1117, he_v1117⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v1117 (by rw [he_v1117]; rfl) h_v1067 h_v1116 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1117, s24, hinv24, h_v1117⟩ growing hG carrying dropping h_v1067 h_v1116 he_v1117 hinv23 e_v1117 s23 v1067 v1116
    store_step with ih.eo__24str_5fflatten s24 v1117 _ hinv24 h64 (hG.rem hrem) h_v1117 as ⟨v1118, s25, hinv25, h_v1118⟩ growing hG carrying dropping h_v1117 hinv24 s24 v1117
    ite_done hinv25 hG with (eo_ite_false_rep _ hx_1013 h_v1118)
  · ite_branch hbv_1013
    ite_stuck hinv21 hG with hx_1013

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1440 (n : Nat) (ih : Specs n) (s62 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv62 : s62.Inv) (h64 : Platform64) (hrem : s62.remaining ≤ n) (h_a0 : Represents.rep s62 a0 x_a0) (h_v4 : Represents.rep s62 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_150_eo__24eo_5fprog_5fconcat_5fcprop s62 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s62.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_150_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s62
  rcases Store.boolean_value_term h_a0 with ⟨hx_1334, hbv_1334⟩ | ⟨hx_1334, hbv_1334⟩ | ⟨hx_1334, hbv_1334⟩
  · ite_branch hbv_1334
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v1334, s63, hinv63, h_v1334⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1335, s64, hinv64, h_v1335⟩ growing hG carrying h_a0 h_v4 h_v1334 dropping
    have h_ite_v1384 := (show if_143_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_143_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s64
      rcases Store.boolean_value_term h_a0 with ⟨hx_1336, hbv_1336⟩ | ⟨hx_1336, hbv_1336⟩ | ⟨hx_1336, hbv_1336⟩
      · ite_branch hbv_1336
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1336, s65, hinv65, h_v1336⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping
        have h_ite_v1343 := (show if_138_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v4 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_138_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s65
          rcases Store.boolean_value_term h_a0 with ⟨hx_1337, hbv_1337⟩ | ⟨hx_1337, hbv_1337⟩ | ⟨hx_1337, hbv_1337⟩
          · ite_branch hbv_1337
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1337, s66, hinv66, h_v1337⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1338, s67, hinv67, h_v1338⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 h_v1337 dropping
            step as ⟨e_v1339, he_v1339⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1339 (by rw [he_v1339]; rfl) h_v1338 h_v4 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1339, s68, hinv68, h_v1339⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 h_v1337 dropping h_v1338 he_v1339 e_v1339 v1338
            step as ⟨e_v1340, he_v1340⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1340 (by rw [he_v1340]; rfl) h_v1337 h_v1339 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1340, s69, hinv69, h_v1340⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 dropping h_v1337 h_v1339 he_v1340 e_v1340 v1337 v1339
            ite_done hinv69 hG with (eo_ite_true_rep _ hx_1337 h_v1340)
          · ite_branch hbv_1337
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1341, s66, hinv66, h_v1341⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 dropping
            step as ⟨e_v1342, he_v1342⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1342 (by rw [he_v1342]; rfl) h_v1341 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1342, s67, hinv67, h_v1342⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 dropping h_v1341 he_v1342 e_v1342 v1341
            ite_done hinv67 hG with (eo_ite_false_rep _ hx_1337 h_v1342)
          · ite_branch hbv_1337
            ite_stuck hinv65 hG with hx_1337)
        store_step with h_ite_v1343 as ⟨v1343, s66, hinv66, h_v1343⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 dropping h_ite_v1343
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s66 0#u32 (0) (by rfl) hinv66 h64 as ⟨v1344, s67, hinv67, h_v1344⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 h_v1343 dropping
        step as ⟨e_v1345, he_v1345⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1345 (by rw [he_v1345]; rfl) h_v1336 h_v1343 h_v1344 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1345, s68, hinv68, h_v1345⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_v1336 h_v1343 h_v1344 he_v1345 e_v1345 v1336 v1343 v1344
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s68 0#u32 (0) (by rfl) hinv68 h64 as ⟨v1346, s69, hinv69, h_v1346⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1347, s70, hinv70, h_v1347⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 dropping
        have h_ite_v1354 := (show if_139_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_139_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s70
          rcases Store.boolean_value_term h_a0 with ⟨hx_1348, hbv_1348⟩ | ⟨hx_1348, hbv_1348⟩ | ⟨hx_1348, hbv_1348⟩
          · ite_branch hbv_1348
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1348, s71, hinv71, h_v1348⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v1349, s72, hinv72, h_v1349⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1348 dropping
            step as ⟨e_v1350, he_v1350⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v1350 (by rw [he_v1350]; rfl) h_v1349 h_v4 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1350, s73, hinv73, h_v1350⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1348 dropping h_v1349 he_v1350 e_v1350 v1349
            step as ⟨e_v1351, he_v1351⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v1351 (by rw [he_v1351]; rfl) h_v1348 h_v1350 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1351, s74, hinv74, h_v1351⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping h_v1348 h_v1350 he_v1351 e_v1351 v1348 v1350
            ite_done hinv74 hG with (eo_ite_true_rep _ hx_1348 h_v1351)
          · ite_branch hbv_1348
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1352, s71, hinv71, h_v1352⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping
            step as ⟨e_v1353, he_v1353⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1353 (by rw [he_v1353]; rfl) h_v1352 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1353, s72, hinv72, h_v1353⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping h_v1352 he_v1353 e_v1353 v1352
            ite_done hinv72 hG with (eo_ite_false_rep _ hx_1348 h_v1353)
          · ite_branch hbv_1348
            ite_stuck hinv70 hG with hx_1348)
        store_step with h_ite_v1354 as ⟨v1354, s71, hinv71, h_v1354⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping h_ite_v1354
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by rfl) hinv71 h64 as ⟨v1355, s72, hinv72, h_v1355⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1354 dropping
        step as ⟨e_v1356, he_v1356⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1356 (by rw [he_v1356]; rfl) h_v1347 h_v1354 h_v1355 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1356, s73, hinv73, h_v1356⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1347 h_v1354 h_v1355 he_v1356 e_v1356 v1347 v1354 v1355
        step as ⟨e_v1357, he_v1357⟩
        store_step with Store.builtin_spec_len s73 e_v1357 (by rw [he_v1357]; rfl) h_v1356 hinv73 h64 as ⟨v1357, s74, hinv74, h_v1357⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1356 he_v1357 e_v1357 v1356
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s74 2#u32 (-2) (by rfl) hinv74 h64 as ⟨v1358, s75, hinv75, h_v1358⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1357 dropping
        step as ⟨e_v1359, he_v1359⟩
        store_step with Store.builtin_spec_add s75 e_v1359 (by rw [he_v1359]; rfl) h_v1357 h_v1358 hinv75 h64 as ⟨v1359, s76, hinv76, h_v1359⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1357 h_v1358 he_v1359 e_v1359 v1357 v1358
        step as ⟨e_v1360, he_v1360⟩
        store_step with Store.builtin_spec_extract s76 e_v1360 (by rw [he_v1360]; rfl) h_v1345 h_v1346 h_v1359 hinv76 h64 as ⟨v1360, s77, hinv77, h_v1360⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_v1345 h_v1346 h_v1359 he_v1360 e_v1360 v1345 v1346 v1359
        ite_done hinv77 hG with (eo_ite_true_rep _ hx_1336 h_v1360)
      · ite_branch hbv_1336
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1361, s65, hinv65, h_v1361⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping
        have h_ite_v1368 := (show if_140_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v4 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_140_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s65
          rcases Store.boolean_value_term h_a0 with ⟨hx_1362, hbv_1362⟩ | ⟨hx_1362, hbv_1362⟩ | ⟨hx_1362, hbv_1362⟩
          · ite_branch hbv_1362
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1362, s66, hinv66, h_v1362⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1363, s67, hinv67, h_v1363⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 h_v1362 dropping
            step as ⟨e_v1364, he_v1364⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1364 (by rw [he_v1364]; rfl) h_v1363 h_v4 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1364, s68, hinv68, h_v1364⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 h_v1362 dropping h_v1363 he_v1364 e_v1364 v1363
            step as ⟨e_v1365, he_v1365⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1365 (by rw [he_v1365]; rfl) h_v1362 h_v1364 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1365, s69, hinv69, h_v1365⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 dropping h_v1362 h_v1364 he_v1365 e_v1365 v1362 v1364
            ite_done hinv69 hG with (eo_ite_true_rep _ hx_1362 h_v1365)
          · ite_branch hbv_1362
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1366, s66, hinv66, h_v1366⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 dropping
            step as ⟨e_v1367, he_v1367⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1367 (by rw [he_v1367]; rfl) h_v1366 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1367, s67, hinv67, h_v1367⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 dropping h_v1366 he_v1367 e_v1367 v1366
            ite_done hinv67 hG with (eo_ite_false_rep _ hx_1362 h_v1367)
          · ite_branch hbv_1362
            ite_stuck hinv65 hG with hx_1362)
        store_step with h_ite_v1368 as ⟨v1368, s66, hinv66, h_v1368⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 dropping h_ite_v1368
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s66 0#u32 (0) (by rfl) hinv66 h64 as ⟨v1369, s67, hinv67, h_v1369⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 h_v1368 dropping
        step as ⟨e_v1370, he_v1370⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1370 (by rw [he_v1370]; rfl) h_v1361 h_v1368 h_v1369 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1370, s68, hinv68, h_v1370⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_v1361 h_v1368 h_v1369 he_v1370 e_v1370 v1361 v1368 v1369
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s68 1#u32 (1) (by rfl) hinv68 h64 as ⟨v1371, s69, hinv69, h_v1371⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1372, s70, hinv70, h_v1372⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 dropping
        have h_ite_v1379 := (show if_141_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_141_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s70
          rcases Store.boolean_value_term h_a0 with ⟨hx_1373, hbv_1373⟩ | ⟨hx_1373, hbv_1373⟩ | ⟨hx_1373, hbv_1373⟩
          · ite_branch hbv_1373
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1373, s71, hinv71, h_v1373⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v1374, s72, hinv72, h_v1374⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1373 dropping
            step as ⟨e_v1375, he_v1375⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v1375 (by rw [he_v1375]; rfl) h_v1374 h_v4 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1375, s73, hinv73, h_v1375⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1373 dropping h_v1374 he_v1375 e_v1375 v1374
            step as ⟨e_v1376, he_v1376⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v1376 (by rw [he_v1376]; rfl) h_v1373 h_v1375 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1376, s74, hinv74, h_v1376⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping h_v1373 h_v1375 he_v1376 e_v1376 v1373 v1375
            ite_done hinv74 hG with (eo_ite_true_rep _ hx_1373 h_v1376)
          · ite_branch hbv_1373
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1377, s71, hinv71, h_v1377⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping
            step as ⟨e_v1378, he_v1378⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1378 (by rw [he_v1378]; rfl) h_v1377 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1378, s72, hinv72, h_v1378⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping h_v1377 he_v1378 e_v1378 v1377
            ite_done hinv72 hG with (eo_ite_false_rep _ hx_1373 h_v1378)
          · ite_branch hbv_1373
            ite_stuck hinv70 hG with hx_1373)
        store_step with h_ite_v1379 as ⟨v1379, s71, hinv71, h_v1379⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping h_ite_v1379
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by rfl) hinv71 h64 as ⟨v1380, s72, hinv72, h_v1380⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1379 dropping
        step as ⟨e_v1381, he_v1381⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1381 (by rw [he_v1381]; rfl) h_v1372 h_v1379 h_v1380 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1381, s73, hinv73, h_v1381⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 dropping h_v1372 h_v1379 h_v1380 he_v1381 e_v1381 v1372 v1379 v1380
        step as ⟨e_v1382, he_v1382⟩
        store_step with Store.builtin_spec_len s73 e_v1382 (by rw [he_v1382]; rfl) h_v1381 hinv73 h64 as ⟨v1382, s74, hinv74, h_v1382⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 dropping h_v1381 he_v1382 e_v1382 v1381
        step as ⟨e_v1383, he_v1383⟩
        store_step with Store.builtin_spec_extract s74 e_v1383 (by rw [he_v1383]; rfl) h_v1370 h_v1371 h_v1382 hinv74 h64 as ⟨v1383, s75, hinv75, h_v1383⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_v1370 h_v1371 h_v1382 he_v1383 e_v1383 v1370 v1371 v1382
        ite_done hinv75 hG with (eo_ite_false_rep _ hx_1336 h_v1383)
      · ite_branch hbv_1336
        ite_stuck hinv64 hG with hx_1336)
    store_step with h_ite_v1384 as ⟨v1384, s65, hinv65, h_v1384⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_ite_v1384
    step as ⟨e_v1385, he_v1385⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v1385 (by rw [he_v1385]; rfl) h_v1335 h_v1384 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1385, s66, hinv66, h_v1385⟩ growing hG carrying h_a0 h_v4 h_v1334 dropping h_v1335 h_v1384 he_v1385 e_v1385 v1335 v1384
    store_step with ih.eo__24str_5fflatten s66 v1385 _ hinv66 h64 (hG.rem hrem) h_v1385 as ⟨v1386, s67, hinv67, h_v1386⟩ growing hG carrying h_a0 h_v4 h_v1334 dropping h_v1385 v1385
    step as ⟨e_v1387, he_v1387⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1387 (by rw [he_v1387]; rfl) h_v1334 h_v1386 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1387, s68, hinv68, h_v1387⟩ growing hG carrying h_a0 h_v4 dropping h_v1334 h_v1386 he_v1387 e_v1387 v1334 v1386
    ite_done hinv68 hG with (eo_ite_true_rep _ hx_1334 h_v1387)
  · ite_branch hbv_1334
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v1388, s63, hinv63, h_v1388⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v1437 := (show if_149_eo__24eo_5fprog_5fconcat_5fcprop s63 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s63.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_149_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s63
      rcases Store.boolean_value_term h_a0 with ⟨hx_1389, hbv_1389⟩ | ⟨hx_1389, hbv_1389⟩ | ⟨hx_1389, hbv_1389⟩
      · ite_branch hbv_1389
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1389, s64, hinv64, h_v1389⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping
        have h_ite_v1396 := (show if_144_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_144_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s64
          rcases Store.boolean_value_term h_a0 with ⟨hx_1390, hbv_1390⟩ | ⟨hx_1390, hbv_1390⟩ | ⟨hx_1390, hbv_1390⟩
          · ite_branch hbv_1390
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1390, s65, hinv65, h_v1390⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1391, s66, hinv66, h_v1391⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 h_v1390 dropping
            step as ⟨e_v1392, he_v1392⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1392 (by rw [he_v1392]; rfl) h_v1391 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1392, s67, hinv67, h_v1392⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 h_v1390 dropping h_v1391 he_v1392 e_v1392 v1391
            step as ⟨e_v1393, he_v1393⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1393 (by rw [he_v1393]; rfl) h_v1390 h_v1392 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1393, s68, hinv68, h_v1393⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 dropping h_v1390 h_v1392 he_v1393 e_v1393 v1390 v1392
            ite_done hinv68 hG with (eo_ite_true_rep _ hx_1390 h_v1393)
          · ite_branch hbv_1390
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1394, s65, hinv65, h_v1394⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 dropping
            step as ⟨e_v1395, he_v1395⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v1395 (by rw [he_v1395]; rfl) h_v1394 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1395, s66, hinv66, h_v1395⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 dropping h_v1394 he_v1395 e_v1395 v1394
            ite_done hinv66 hG with (eo_ite_false_rep _ hx_1390 h_v1395)
          · ite_branch hbv_1390
            ite_stuck hinv64 hG with hx_1390)
        store_step with h_ite_v1396 as ⟨v1396, s65, hinv65, h_v1396⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 dropping h_ite_v1396
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by rfl) hinv65 h64 as ⟨v1397, s66, hinv66, h_v1397⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 h_v1396 dropping
        step as ⟨e_v1398, he_v1398⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v1398 (by rw [he_v1398]; rfl) h_v1389 h_v1396 h_v1397 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1398, s67, hinv67, h_v1398⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping h_v1389 h_v1396 h_v1397 he_v1398 e_v1398 v1389 v1396 v1397
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s67 0#u32 (0) (by rfl) hinv67 h64 as ⟨v1399, s68, hinv68, h_v1399⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v1400, s69, hinv69, h_v1400⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 dropping
        have h_ite_v1407 := (show if_145_eo__24eo_5fprog_5fconcat_5fcprop s69 a0 v4 ⦃ r s' => s'.Inv ∧ s69.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_145_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s69
          rcases Store.boolean_value_term h_a0 with ⟨hx_1401, hbv_1401⟩ | ⟨hx_1401, hbv_1401⟩ | ⟨hx_1401, hbv_1401⟩
          · ite_branch hbv_1401
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1401, s70, hinv70, h_v1401⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1402, s71, hinv71, h_v1402⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 h_v1401 dropping
            step as ⟨e_v1403, he_v1403⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1403 (by rw [he_v1403]; rfl) h_v1402 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1403, s72, hinv72, h_v1403⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 h_v1401 dropping h_v1402 he_v1403 e_v1403 v1402
            step as ⟨e_v1404, he_v1404⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1404 (by rw [he_v1404]; rfl) h_v1401 h_v1403 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1404, s73, hinv73, h_v1404⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 dropping h_v1401 h_v1403 he_v1404 e_v1404 v1401 v1403
            ite_done hinv73 hG with (eo_ite_true_rep _ hx_1401 h_v1404)
          · ite_branch hbv_1401
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1405, s70, hinv70, h_v1405⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 dropping
            step as ⟨e_v1406, he_v1406⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v1406 (by rw [he_v1406]; rfl) h_v1405 h_v4 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1406, s71, hinv71, h_v1406⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 dropping h_v1405 he_v1406 e_v1406 v1405
            ite_done hinv71 hG with (eo_ite_false_rep _ hx_1401 h_v1406)
          · ite_branch hbv_1401
            ite_stuck hinv69 hG with hx_1401)
        store_step with h_ite_v1407 as ⟨v1407, s70, hinv70, h_v1407⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 dropping h_ite_v1407
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by rfl) hinv70 h64 as ⟨v1408, s71, hinv71, h_v1408⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 h_v1407 dropping
        step as ⟨e_v1409, he_v1409⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1409 (by rw [he_v1409]; rfl) h_v1400 h_v1407 h_v1408 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1409, s72, hinv72, h_v1409⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 dropping h_v1400 h_v1407 h_v1408 he_v1409 e_v1409 v1400 v1407 v1408
        step as ⟨e_v1410, he_v1410⟩
        store_step with Store.builtin_spec_len s72 e_v1410 (by rw [he_v1410]; rfl) h_v1409 hinv72 h64 as ⟨v1410, s73, hinv73, h_v1410⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 dropping h_v1409 he_v1410 e_v1410 v1409
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s73 2#u32 (-2) (by rfl) hinv73 h64 as ⟨v1411, s74, hinv74, h_v1411⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1410 dropping
        step as ⟨e_v1412, he_v1412⟩
        store_step with Store.builtin_spec_add s74 e_v1412 (by rw [he_v1412]; rfl) h_v1410 h_v1411 hinv74 h64 as ⟨v1412, s75, hinv75, h_v1412⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 dropping h_v1410 h_v1411 he_v1412 e_v1412 v1410 v1411
        step as ⟨e_v1413, he_v1413⟩
        store_step with Store.builtin_spec_extract s75 e_v1413 (by rw [he_v1413]; rfl) h_v1398 h_v1399 h_v1412 hinv75 h64 as ⟨v1413, s76, hinv76, h_v1413⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping h_v1398 h_v1399 h_v1412 he_v1413 hinv75 e_v1413 s75 v1398 v1399 v1412
        ite_done hinv76 hG with (eo_ite_true_rep _ hx_1389 h_v1413)
      · ite_branch hbv_1389
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1414, s64, hinv64, h_v1414⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping
        have h_ite_v1421 := (show if_146_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_146_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s64
          rcases Store.boolean_value_term h_a0 with ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩
          · ite_branch hbv_1415
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1415, s65, hinv65, h_v1415⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1416, s66, hinv66, h_v1416⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 h_v1415 dropping
            step as ⟨e_v1417, he_v1417⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1417 (by rw [he_v1417]; rfl) h_v1416 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1417, s67, hinv67, h_v1417⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 h_v1415 dropping h_v1416 he_v1417 e_v1417 v1416
            step as ⟨e_v1418, he_v1418⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1418 (by rw [he_v1418]; rfl) h_v1415 h_v1417 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1418, s68, hinv68, h_v1418⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 dropping h_v1415 h_v1417 he_v1418 e_v1418 v1415 v1417
            ite_done hinv68 hG with (eo_ite_true_rep _ hx_1415 h_v1418)
          · ite_branch hbv_1415
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1419, s65, hinv65, h_v1419⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 dropping
            step as ⟨e_v1420, he_v1420⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v1420 (by rw [he_v1420]; rfl) h_v1419 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1420, s66, hinv66, h_v1420⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 dropping h_v1419 he_v1420 e_v1420 v1419
            ite_done hinv66 hG with (eo_ite_false_rep _ hx_1415 h_v1420)
          · ite_branch hbv_1415
            ite_stuck hinv64 hG with hx_1415)
        store_step with h_ite_v1421 as ⟨v1421, s65, hinv65, h_v1421⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 dropping h_ite_v1421
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by rfl) hinv65 h64 as ⟨v1422, s66, hinv66, h_v1422⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 h_v1421 dropping
        step as ⟨e_v1423, he_v1423⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v1423 (by rw [he_v1423]; rfl) h_v1414 h_v1421 h_v1422 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1423, s67, hinv67, h_v1423⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping h_v1414 h_v1421 h_v1422 he_v1423 e_v1423 v1414 v1421 v1422
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by rfl) hinv67 h64 as ⟨v1424, s68, hinv68, h_v1424⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1423 dropping hinv67 s67
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v1425, s69, hinv69, h_v1425⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1423 h_v1424 dropping hinv68 s68
        have h_ite_v1432 := (show if_147_eo__24eo_5fprog_5fconcat_5fcprop s69 a0 v4 ⦃ r s' => s'.Inv ∧ s69.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_147_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s69
          rcases Store.boolean_value_term h_a0 with ⟨hx_1426, hbv_1426⟩ | ⟨hx_1426, hbv_1426⟩ | ⟨hx_1426, hbv_1426⟩
          · ite_branch hbv_1426
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1426, s70, hinv70, h_v1426⟩ growing hG carrying h_v4 h_v1388 h_v1423 h_v1424 h_v1425 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1427, s71, hinv71, h_v1427⟩ growing hG carrying h_v4 h_v1388 h_v1423 h_v1424 h_v1425 h_v1426 dropping
            step as ⟨e_v1428, he_v1428⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1428 (by rw [he_v1428]; rfl) h_v1427 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1428, s72, hinv72, h_v1428⟩ growing hG carrying h_v4 h_v1388 h_v1423 h_v1424 h_v1425 h_v1426 dropping h_v1427 he_v1428 e_v1428 v1427
            step as ⟨e_v1429, he_v1429⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1429 (by rw [he_v1429]; rfl) h_v1426 h_v1428 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1429, s73, hinv73, h_v1429⟩ growing hG carrying h_v4 h_v1388 h_v1423 h_v1424 h_v1425 dropping h_v1426 h_v1428 he_v1429 e_v1429 v1426 v1428
            ite_done hinv73 hG with (eo_ite_true_rep _ hx_1426 h_v1429)
          · ite_branch hbv_1426
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1430, s70, hinv70, h_v1430⟩ growing hG carrying h_v4 h_v1388 h_v1423 h_v1424 h_v1425 dropping h_a0
            step as ⟨e_v1431, he_v1431⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v1431 (by rw [he_v1431]; rfl) h_v1430 h_v4 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1431, s71, hinv71, h_v1431⟩ growing hG carrying h_v1388 h_v1423 h_v1424 h_v1425 dropping h_v1430 h_v4 he_v1431 e_v1431 v1430 v4
            ite_done hinv71 hG with (eo_ite_false_rep _ hx_1426 h_v1431)
          · ite_branch hbv_1426
            ite_stuck hinv69 hG with hx_1426)
        store_step with h_ite_v1432 as ⟨v1432, s70, hinv70, h_v1432⟩ growing hG carrying h_v1388 h_v1423 h_v1424 h_v1425 dropping h_a0 h_ite_v1432 hinv69 s69 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by rfl) hinv70 h64 as ⟨v1433, s71, hinv71, h_v1433⟩ growing hG carrying h_v1388 h_v1423 h_v1424 h_v1425 h_v1432 dropping hinv70 s70
        step as ⟨e_v1434, he_v1434⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1434 (by rw [he_v1434]; rfl) h_v1425 h_v1432 h_v1433 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1434, s72, hinv72, h_v1434⟩ growing hG carrying h_v1388 h_v1423 h_v1424 dropping h_v1425 h_v1432 h_v1433 he_v1434 hinv71 e_v1434 s71 v1425 v1432 v1433
        step as ⟨e_v1435, he_v1435⟩
        store_step with Store.builtin_spec_len s72 e_v1435 (by rw [he_v1435]; rfl) h_v1434 hinv72 h64 as ⟨v1435, s73, hinv73, h_v1435⟩ growing hG carrying h_v1388 h_v1423 h_v1424 dropping h_v1434 he_v1435 hinv72 e_v1435 s72 v1434
        step as ⟨e_v1436, he_v1436⟩
        store_step with Store.builtin_spec_extract s73 e_v1436 (by rw [he_v1436]; rfl) h_v1423 h_v1424 h_v1435 hinv73 h64 as ⟨v1436, s74, hinv74, h_v1436⟩ growing hG carrying h_v1388 dropping h_v1423 h_v1424 h_v1435 he_v1436 hinv73 e_v1436 s73 v1423 v1424 v1435
        ite_done hinv74 hG with (eo_ite_false_rep _ hx_1389 h_v1436)
      · ite_branch hbv_1389
        ite_stuck hinv63 hG with hx_1389)
    store_step with h_ite_v1437 as ⟨v1437, s64, hinv64, h_v1437⟩ growing hG carrying h_v1388 dropping h_a0 h_ite_v1437 hinv63 s63 v4
    step as ⟨e_v1438, he_v1438⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s64 e_v1438 (by rw [he_v1438]; rfl) h_v1388 h_v1437 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1438, s65, hinv65, h_v1438⟩ growing hG carrying dropping h_v1388 h_v1437 he_v1438 hinv64 e_v1438 s64 v1388 v1437
    store_step with ih.eo__24str_5fflatten s65 v1438 _ hinv65 h64 (hG.rem hrem) h_v1438 as ⟨v1439, s66, hinv66, h_v1439⟩ growing hG carrying dropping h_v1438 hinv65 s65 v1438
    ite_done hinv66 hG with (eo_ite_false_rep _ hx_1334 h_v1439)
  · ite_branch hbv_1334
    ite_stuck hinv62 hG with hx_1334

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1600 (n : Nat) (ih : Specs n) (s82 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv82 : s82.Inv) (h64 : Platform64) (hrem : s82.remaining ≤ n) (h_a0 : Represents.rep s82 a0 x_a0) (h_v4 : Represents.rep s82 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_167_eo__24eo_5fprog_5fconcat_5fcprop s82 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s82.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_167_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s82
  rcases Store.boolean_value_term h_a0 with ⟨hx_1494, hbv_1494⟩ | ⟨hx_1494, hbv_1494⟩ | ⟨hx_1494, hbv_1494⟩
  · ite_branch hbv_1494
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v1494, s83, hinv83, h_v1494⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1495, s84, hinv84, h_v1495⟩ growing hG carrying h_a0 h_v4 h_v1494 dropping
    have h_ite_v1544 := (show if_160_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_160_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s84
      rcases Store.boolean_value_term h_a0 with ⟨hx_1496, hbv_1496⟩ | ⟨hx_1496, hbv_1496⟩ | ⟨hx_1496, hbv_1496⟩
      · ite_branch hbv_1496
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1496, s85, hinv85, h_v1496⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping
        have h_ite_v1503 := (show if_155_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_155_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s85
          rcases Store.boolean_value_term h_a0 with ⟨hx_1497, hbv_1497⟩ | ⟨hx_1497, hbv_1497⟩ | ⟨hx_1497, hbv_1497⟩
          · ite_branch hbv_1497
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1497, s86, hinv86, h_v1497⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1498, s87, hinv87, h_v1498⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 h_v1497 dropping
            step as ⟨e_v1499, he_v1499⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1499 (by rw [he_v1499]; rfl) h_v1498 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1499, s88, hinv88, h_v1499⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 h_v1497 dropping h_v1498 he_v1499 e_v1499 v1498
            step as ⟨e_v1500, he_v1500⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1500 (by rw [he_v1500]; rfl) h_v1497 h_v1499 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1500, s89, hinv89, h_v1500⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 dropping h_v1497 h_v1499 he_v1500 e_v1500 v1497 v1499
            ite_done hinv89 hG with (eo_ite_true_rep _ hx_1497 h_v1500)
          · ite_branch hbv_1497
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1501, s86, hinv86, h_v1501⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 dropping
            step as ⟨e_v1502, he_v1502⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1502 (by rw [he_v1502]; rfl) h_v1501 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1502, s87, hinv87, h_v1502⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 dropping h_v1501 he_v1502 e_v1502 v1501
            ite_done hinv87 hG with (eo_ite_false_rep _ hx_1497 h_v1502)
          · ite_branch hbv_1497
            ite_stuck hinv85 hG with hx_1497)
        store_step with h_ite_v1503 as ⟨v1503, s86, hinv86, h_v1503⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 dropping h_ite_v1503
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by rfl) hinv86 h64 as ⟨v1504, s87, hinv87, h_v1504⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 h_v1503 dropping
        step as ⟨e_v1505, he_v1505⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1505 (by rw [he_v1505]; rfl) h_v1496 h_v1503 h_v1504 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1505, s88, hinv88, h_v1505⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_v1496 h_v1503 h_v1504 he_v1505 e_v1505 v1496 v1503 v1504
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s88 0#u32 (0) (by rfl) hinv88 h64 as ⟨v1506, s89, hinv89, h_v1506⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v1507, s90, hinv90, h_v1507⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 dropping
        have h_ite_v1514 := (show if_156_eo__24eo_5fprog_5fconcat_5fcprop s90 a0 v4 ⦃ r s' => s'.Inv ∧ s90.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_156_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s90
          rcases Store.boolean_value_term h_a0 with ⟨hx_1508, hbv_1508⟩ | ⟨hx_1508, hbv_1508⟩ | ⟨hx_1508, hbv_1508⟩
          · ite_branch hbv_1508
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v1508, s91, hinv91, h_v1508⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s91 hinv91 h64 as ⟨v1509, s92, hinv92, h_v1509⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1508 dropping
            step as ⟨e_v1510, he_v1510⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v1510 (by rw [he_v1510]; rfl) h_v1509 h_v4 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1510, s93, hinv93, h_v1510⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1508 dropping h_v1509 he_v1510 e_v1510 v1509
            step as ⟨e_v1511, he_v1511⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s93 e_v1511 (by rw [he_v1511]; rfl) h_v1508 h_v1510 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1511, s94, hinv94, h_v1511⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping h_v1508 h_v1510 he_v1511 e_v1511 v1508 v1510
            ite_done hinv94 hG with (eo_ite_true_rep _ hx_1508 h_v1511)
          · ite_branch hbv_1508
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v1512, s91, hinv91, h_v1512⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping
            step as ⟨e_v1513, he_v1513⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1513 (by rw [he_v1513]; rfl) h_v1512 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1513, s92, hinv92, h_v1513⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping h_v1512 he_v1513 e_v1513 v1512
            ite_done hinv92 hG with (eo_ite_false_rep _ hx_1508 h_v1513)
          · ite_branch hbv_1508
            ite_stuck hinv90 hG with hx_1508)
        store_step with h_ite_v1514 as ⟨v1514, s91, hinv91, h_v1514⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping h_ite_v1514
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by rfl) hinv91 h64 as ⟨v1515, s92, hinv92, h_v1515⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1514 dropping
        step as ⟨e_v1516, he_v1516⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1516 (by rw [he_v1516]; rfl) h_v1507 h_v1514 h_v1515 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1516, s93, hinv93, h_v1516⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1507 h_v1514 h_v1515 he_v1516 e_v1516 v1507 v1514 v1515
        step as ⟨e_v1517, he_v1517⟩
        store_step with Store.builtin_spec_len s93 e_v1517 (by rw [he_v1517]; rfl) h_v1516 hinv93 h64 as ⟨v1517, s94, hinv94, h_v1517⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1516 he_v1517 e_v1517 v1516
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s94 2#u32 (-2) (by rfl) hinv94 h64 as ⟨v1518, s95, hinv95, h_v1518⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1517 dropping
        step as ⟨e_v1519, he_v1519⟩
        store_step with Store.builtin_spec_add s95 e_v1519 (by rw [he_v1519]; rfl) h_v1517 h_v1518 hinv95 h64 as ⟨v1519, s96, hinv96, h_v1519⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1517 h_v1518 he_v1519 e_v1519 v1517 v1518
        step as ⟨e_v1520, he_v1520⟩
        store_step with Store.builtin_spec_extract s96 e_v1520 (by rw [he_v1520]; rfl) h_v1505 h_v1506 h_v1519 hinv96 h64 as ⟨v1520, s97, hinv97, h_v1520⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_v1505 h_v1506 h_v1519 he_v1520 e_v1520 v1505 v1506 v1519
        ite_done hinv97 hG with (eo_ite_true_rep _ hx_1496 h_v1520)
      · ite_branch hbv_1496
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1521, s85, hinv85, h_v1521⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping
        have h_ite_v1528 := (show if_157_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_157_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s85
          rcases Store.boolean_value_term h_a0 with ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩
          · ite_branch hbv_1522
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1522, s86, hinv86, h_v1522⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1523, s87, hinv87, h_v1523⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 h_v1522 dropping
            step as ⟨e_v1524, he_v1524⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1524 (by rw [he_v1524]; rfl) h_v1523 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1524, s88, hinv88, h_v1524⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 h_v1522 dropping h_v1523 he_v1524 e_v1524 v1523
            step as ⟨e_v1525, he_v1525⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1525 (by rw [he_v1525]; rfl) h_v1522 h_v1524 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1525, s89, hinv89, h_v1525⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 dropping h_v1522 h_v1524 he_v1525 e_v1525 v1522 v1524
            ite_done hinv89 hG with (eo_ite_true_rep _ hx_1522 h_v1525)
          · ite_branch hbv_1522
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1526, s86, hinv86, h_v1526⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 dropping
            step as ⟨e_v1527, he_v1527⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1527 (by rw [he_v1527]; rfl) h_v1526 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1527, s87, hinv87, h_v1527⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 dropping h_v1526 he_v1527 e_v1527 v1526
            ite_done hinv87 hG with (eo_ite_false_rep _ hx_1522 h_v1527)
          · ite_branch hbv_1522
            ite_stuck hinv85 hG with hx_1522)
        store_step with h_ite_v1528 as ⟨v1528, s86, hinv86, h_v1528⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 dropping h_ite_v1528
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by rfl) hinv86 h64 as ⟨v1529, s87, hinv87, h_v1529⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 h_v1528 dropping
        step as ⟨e_v1530, he_v1530⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1530 (by rw [he_v1530]; rfl) h_v1521 h_v1528 h_v1529 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1530, s88, hinv88, h_v1530⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_v1521 h_v1528 h_v1529 he_v1530 e_v1530 v1521 v1528 v1529
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s88 1#u32 (1) (by rfl) hinv88 h64 as ⟨v1531, s89, hinv89, h_v1531⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v1532, s90, hinv90, h_v1532⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 dropping
        have h_ite_v1539 := (show if_158_eo__24eo_5fprog_5fconcat_5fcprop s90 a0 v4 ⦃ r s' => s'.Inv ∧ s90.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_158_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s90
          rcases Store.boolean_value_term h_a0 with ⟨hx_1533, hbv_1533⟩ | ⟨hx_1533, hbv_1533⟩ | ⟨hx_1533, hbv_1533⟩
          · ite_branch hbv_1533
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v1533, s91, hinv91, h_v1533⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s91 hinv91 h64 as ⟨v1534, s92, hinv92, h_v1534⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1533 dropping
            step as ⟨e_v1535, he_v1535⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v1535 (by rw [he_v1535]; rfl) h_v1534 h_v4 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1535, s93, hinv93, h_v1535⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1533 dropping h_v1534 he_v1535 e_v1535 v1534
            step as ⟨e_v1536, he_v1536⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s93 e_v1536 (by rw [he_v1536]; rfl) h_v1533 h_v1535 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1536, s94, hinv94, h_v1536⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping h_v1533 h_v1535 he_v1536 e_v1536 v1533 v1535
            ite_done hinv94 hG with (eo_ite_true_rep _ hx_1533 h_v1536)
          · ite_branch hbv_1533
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v1537, s91, hinv91, h_v1537⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping
            step as ⟨e_v1538, he_v1538⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1538 (by rw [he_v1538]; rfl) h_v1537 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1538, s92, hinv92, h_v1538⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping h_v1537 he_v1538 e_v1538 v1537
            ite_done hinv92 hG with (eo_ite_false_rep _ hx_1533 h_v1538)
          · ite_branch hbv_1533
            ite_stuck hinv90 hG with hx_1533)
        store_step with h_ite_v1539 as ⟨v1539, s91, hinv91, h_v1539⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping h_ite_v1539
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by rfl) hinv91 h64 as ⟨v1540, s92, hinv92, h_v1540⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1539 dropping
        step as ⟨e_v1541, he_v1541⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1541 (by rw [he_v1541]; rfl) h_v1532 h_v1539 h_v1540 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1541, s93, hinv93, h_v1541⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 dropping h_v1532 h_v1539 h_v1540 he_v1541 e_v1541 v1532 v1539 v1540
        step as ⟨e_v1542, he_v1542⟩
        store_step with Store.builtin_spec_len s93 e_v1542 (by rw [he_v1542]; rfl) h_v1541 hinv93 h64 as ⟨v1542, s94, hinv94, h_v1542⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 dropping h_v1541 he_v1542 e_v1542 v1541
        step as ⟨e_v1543, he_v1543⟩
        store_step with Store.builtin_spec_extract s94 e_v1543 (by rw [he_v1543]; rfl) h_v1530 h_v1531 h_v1542 hinv94 h64 as ⟨v1543, s95, hinv95, h_v1543⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_v1530 h_v1531 h_v1542 he_v1543 e_v1543 v1530 v1531 v1542
        ite_done hinv95 hG with (eo_ite_false_rep _ hx_1496 h_v1543)
      · ite_branch hbv_1496
        ite_stuck hinv84 hG with hx_1496)
    store_step with h_ite_v1544 as ⟨v1544, s85, hinv85, h_v1544⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_ite_v1544
    step as ⟨e_v1545, he_v1545⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v1545 (by rw [he_v1545]; rfl) h_v1495 h_v1544 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1545, s86, hinv86, h_v1545⟩ growing hG carrying h_a0 h_v4 h_v1494 dropping h_v1495 h_v1544 he_v1545 e_v1545 v1495 v1544
    store_step with ih.eo__24str_5fflatten s86 v1545 _ hinv86 h64 (hG.rem hrem) h_v1545 as ⟨v1546, s87, hinv87, h_v1546⟩ growing hG carrying h_a0 h_v4 h_v1494 dropping h_v1545 v1545
    step as ⟨e_v1547, he_v1547⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1547 (by rw [he_v1547]; rfl) h_v1494 h_v1546 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1547, s88, hinv88, h_v1547⟩ growing hG carrying h_a0 h_v4 dropping h_v1494 h_v1546 he_v1547 e_v1547 v1494 v1546
    ite_done hinv88 hG with (eo_ite_true_rep _ hx_1494 h_v1547)
  · ite_branch hbv_1494
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v1548, s83, hinv83, h_v1548⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v1597 := (show if_166_eo__24eo_5fprog_5fconcat_5fcprop s83 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s83.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_166_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s83
      rcases Store.boolean_value_term h_a0 with ⟨hx_1549, hbv_1549⟩ | ⟨hx_1549, hbv_1549⟩ | ⟨hx_1549, hbv_1549⟩
      · ite_branch hbv_1549
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1549, s84, hinv84, h_v1549⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping
        have h_ite_v1556 := (show if_161_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_161_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s84
          rcases Store.boolean_value_term h_a0 with ⟨hx_1550, hbv_1550⟩ | ⟨hx_1550, hbv_1550⟩ | ⟨hx_1550, hbv_1550⟩
          · ite_branch hbv_1550
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1550, s85, hinv85, h_v1550⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1551, s86, hinv86, h_v1551⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 h_v1550 dropping
            step as ⟨e_v1552, he_v1552⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1552 (by rw [he_v1552]; rfl) h_v1551 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1552, s87, hinv87, h_v1552⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 h_v1550 dropping h_v1551 he_v1552 e_v1552 v1551
            step as ⟨e_v1553, he_v1553⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1553 (by rw [he_v1553]; rfl) h_v1550 h_v1552 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1553, s88, hinv88, h_v1553⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 dropping h_v1550 h_v1552 he_v1553 e_v1553 v1550 v1552
            ite_done hinv88 hG with (eo_ite_true_rep _ hx_1550 h_v1553)
          · ite_branch hbv_1550
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1554, s85, hinv85, h_v1554⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 dropping
            step as ⟨e_v1555, he_v1555⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v1555 (by rw [he_v1555]; rfl) h_v1554 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1555, s86, hinv86, h_v1555⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 dropping h_v1554 he_v1555 e_v1555 v1554
            ite_done hinv86 hG with (eo_ite_false_rep _ hx_1550 h_v1555)
          · ite_branch hbv_1550
            ite_stuck hinv84 hG with hx_1550)
        store_step with h_ite_v1556 as ⟨v1556, s85, hinv85, h_v1556⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 dropping h_ite_v1556
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by rfl) hinv85 h64 as ⟨v1557, s86, hinv86, h_v1557⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 h_v1556 dropping
        step as ⟨e_v1558, he_v1558⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v1558 (by rw [he_v1558]; rfl) h_v1549 h_v1556 h_v1557 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1558, s87, hinv87, h_v1558⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping h_v1549 h_v1556 h_v1557 he_v1558 e_v1558 v1549 v1556 v1557
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s87 0#u32 (0) (by rfl) hinv87 h64 as ⟨v1559, s88, hinv88, h_v1559⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s88 hinv88 h64 as ⟨v1560, s89, hinv89, h_v1560⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 dropping
        have h_ite_v1567 := (show if_162_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 v4 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_162_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s89
          rcases Store.boolean_value_term h_a0 with ⟨hx_1561, hbv_1561⟩ | ⟨hx_1561, hbv_1561⟩ | ⟨hx_1561, hbv_1561⟩
          · ite_branch hbv_1561
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v1561, s90, hinv90, h_v1561⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v1562, s91, hinv91, h_v1562⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 h_v1561 dropping
            step as ⟨e_v1563, he_v1563⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1563 (by rw [he_v1563]; rfl) h_v1562 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1563, s92, hinv92, h_v1563⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 h_v1561 dropping h_v1562 he_v1563 e_v1563 v1562
            step as ⟨e_v1564, he_v1564⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1564 (by rw [he_v1564]; rfl) h_v1561 h_v1563 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1564, s93, hinv93, h_v1564⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 dropping h_v1561 h_v1563 he_v1564 e_v1564 v1561 v1563
            ite_done hinv93 hG with (eo_ite_true_rep _ hx_1561 h_v1564)
          · ite_branch hbv_1561
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v1565, s90, hinv90, h_v1565⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 dropping
            step as ⟨e_v1566, he_v1566⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s90 e_v1566 (by rw [he_v1566]; rfl) h_v1565 h_v4 hinv90 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1566, s91, hinv91, h_v1566⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 dropping h_v1565 he_v1566 e_v1566 v1565
            ite_done hinv91 hG with (eo_ite_false_rep _ hx_1561 h_v1566)
          · ite_branch hbv_1561
            ite_stuck hinv89 hG with hx_1561)
        store_step with h_ite_v1567 as ⟨v1567, s90, hinv90, h_v1567⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 dropping h_ite_v1567
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by rfl) hinv90 h64 as ⟨v1568, s91, hinv91, h_v1568⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 h_v1567 dropping
        step as ⟨e_v1569, he_v1569⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1569 (by rw [he_v1569]; rfl) h_v1560 h_v1567 h_v1568 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1569, s92, hinv92, h_v1569⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 dropping h_v1560 h_v1567 h_v1568 he_v1569 e_v1569 v1560 v1567 v1568
        step as ⟨e_v1570, he_v1570⟩
        store_step with Store.builtin_spec_len s92 e_v1570 (by rw [he_v1570]; rfl) h_v1569 hinv92 h64 as ⟨v1570, s93, hinv93, h_v1570⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 dropping h_v1569 he_v1570 e_v1570 v1569
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s93 2#u32 (-2) (by rfl) hinv93 h64 as ⟨v1571, s94, hinv94, h_v1571⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1570 dropping
        step as ⟨e_v1572, he_v1572⟩
        store_step with Store.builtin_spec_add s94 e_v1572 (by rw [he_v1572]; rfl) h_v1570 h_v1571 hinv94 h64 as ⟨v1572, s95, hinv95, h_v1572⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 dropping h_v1570 h_v1571 he_v1572 e_v1572 v1570 v1571
        step as ⟨e_v1573, he_v1573⟩
        store_step with Store.builtin_spec_extract s95 e_v1573 (by rw [he_v1573]; rfl) h_v1558 h_v1559 h_v1572 hinv95 h64 as ⟨v1573, s96, hinv96, h_v1573⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping h_v1558 h_v1559 h_v1572 he_v1573 hinv95 e_v1573 s95 v1558 v1559 v1572
        ite_done hinv96 hG with (eo_ite_true_rep _ hx_1549 h_v1573)
      · ite_branch hbv_1549
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1574, s84, hinv84, h_v1574⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping
        have h_ite_v1581 := (show if_163_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_163_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s84
          rcases Store.boolean_value_term h_a0 with ⟨hx_1575, hbv_1575⟩ | ⟨hx_1575, hbv_1575⟩ | ⟨hx_1575, hbv_1575⟩
          · ite_branch hbv_1575
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1575, s85, hinv85, h_v1575⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1576, s86, hinv86, h_v1576⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 h_v1575 dropping
            step as ⟨e_v1577, he_v1577⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1577 (by rw [he_v1577]; rfl) h_v1576 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1577, s87, hinv87, h_v1577⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 h_v1575 dropping h_v1576 he_v1577 e_v1577 v1576
            step as ⟨e_v1578, he_v1578⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1578 (by rw [he_v1578]; rfl) h_v1575 h_v1577 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1578, s88, hinv88, h_v1578⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 dropping h_v1575 h_v1577 he_v1578 e_v1578 v1575 v1577
            ite_done hinv88 hG with (eo_ite_true_rep _ hx_1575 h_v1578)
          · ite_branch hbv_1575
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1579, s85, hinv85, h_v1579⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 dropping
            step as ⟨e_v1580, he_v1580⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v1580 (by rw [he_v1580]; rfl) h_v1579 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1580, s86, hinv86, h_v1580⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 dropping h_v1579 he_v1580 e_v1580 v1579
            ite_done hinv86 hG with (eo_ite_false_rep _ hx_1575 h_v1580)
          · ite_branch hbv_1575
            ite_stuck hinv84 hG with hx_1575)
        store_step with h_ite_v1581 as ⟨v1581, s85, hinv85, h_v1581⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 dropping h_ite_v1581
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by rfl) hinv85 h64 as ⟨v1582, s86, hinv86, h_v1582⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 h_v1581 dropping
        step as ⟨e_v1583, he_v1583⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v1583 (by rw [he_v1583]; rfl) h_v1574 h_v1581 h_v1582 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1583, s87, hinv87, h_v1583⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping h_v1574 h_v1581 h_v1582 he_v1583 e_v1583 v1574 v1581 v1582
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s87 1#u32 (1) (by rfl) hinv87 h64 as ⟨v1584, s88, hinv88, h_v1584⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1583 dropping hinv87 s87
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s88 hinv88 h64 as ⟨v1585, s89, hinv89, h_v1585⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1583 h_v1584 dropping hinv88 s88
        have h_ite_v1592 := (show if_164_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 v4 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_164_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s89
          rcases Store.boolean_value_term h_a0 with ⟨hx_1586, hbv_1586⟩ | ⟨hx_1586, hbv_1586⟩ | ⟨hx_1586, hbv_1586⟩
          · ite_branch hbv_1586
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v1586, s90, hinv90, h_v1586⟩ growing hG carrying h_v4 h_v1548 h_v1583 h_v1584 h_v1585 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s90 hinv90 h64 as ⟨v1587, s91, hinv91, h_v1587⟩ growing hG carrying h_v4 h_v1548 h_v1583 h_v1584 h_v1585 h_v1586 dropping
            step as ⟨e_v1588, he_v1588⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1588 (by rw [he_v1588]; rfl) h_v1587 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1588, s92, hinv92, h_v1588⟩ growing hG carrying h_v4 h_v1548 h_v1583 h_v1584 h_v1585 h_v1586 dropping h_v1587 he_v1588 e_v1588 v1587
            step as ⟨e_v1589, he_v1589⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1589 (by rw [he_v1589]; rfl) h_v1586 h_v1588 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1589, s93, hinv93, h_v1589⟩ growing hG carrying h_v4 h_v1548 h_v1583 h_v1584 h_v1585 dropping h_v1586 h_v1588 he_v1589 e_v1589 v1586 v1588
            ite_done hinv93 hG with (eo_ite_true_rep _ hx_1586 h_v1589)
          · ite_branch hbv_1586
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s89 hinv89 h64 as ⟨v1590, s90, hinv90, h_v1590⟩ growing hG carrying h_v4 h_v1548 h_v1583 h_v1584 h_v1585 dropping h_a0
            step as ⟨e_v1591, he_v1591⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s90 e_v1591 (by rw [he_v1591]; rfl) h_v1590 h_v4 hinv90 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1591, s91, hinv91, h_v1591⟩ growing hG carrying h_v1548 h_v1583 h_v1584 h_v1585 dropping h_v1590 h_v4 he_v1591 e_v1591 v1590 v4
            ite_done hinv91 hG with (eo_ite_false_rep _ hx_1586 h_v1591)
          · ite_branch hbv_1586
            ite_stuck hinv89 hG with hx_1586)
        store_step with h_ite_v1592 as ⟨v1592, s90, hinv90, h_v1592⟩ growing hG carrying h_v1548 h_v1583 h_v1584 h_v1585 dropping h_a0 h_ite_v1592 hinv89 s89 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by rfl) hinv90 h64 as ⟨v1593, s91, hinv91, h_v1593⟩ growing hG carrying h_v1548 h_v1583 h_v1584 h_v1585 h_v1592 dropping hinv90 s90
        step as ⟨e_v1594, he_v1594⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1594 (by rw [he_v1594]; rfl) h_v1585 h_v1592 h_v1593 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1594, s92, hinv92, h_v1594⟩ growing hG carrying h_v1548 h_v1583 h_v1584 dropping h_v1585 h_v1592 h_v1593 he_v1594 hinv91 e_v1594 s91 v1585 v1592 v1593
        step as ⟨e_v1595, he_v1595⟩
        store_step with Store.builtin_spec_len s92 e_v1595 (by rw [he_v1595]; rfl) h_v1594 hinv92 h64 as ⟨v1595, s93, hinv93, h_v1595⟩ growing hG carrying h_v1548 h_v1583 h_v1584 dropping h_v1594 he_v1595 hinv92 e_v1595 s92 v1594
        step as ⟨e_v1596, he_v1596⟩
        store_step with Store.builtin_spec_extract s93 e_v1596 (by rw [he_v1596]; rfl) h_v1583 h_v1584 h_v1595 hinv93 h64 as ⟨v1596, s94, hinv94, h_v1596⟩ growing hG carrying h_v1548 dropping h_v1583 h_v1584 h_v1595 he_v1596 hinv93 e_v1596 s93 v1583 v1584 v1595
        ite_done hinv94 hG with (eo_ite_false_rep _ hx_1549 h_v1596)
      · ite_branch hbv_1549
        ite_stuck hinv83 hG with hx_1549)
    store_step with h_ite_v1597 as ⟨v1597, s84, hinv84, h_v1597⟩ growing hG carrying h_v1548 dropping h_a0 h_ite_v1597 hinv83 s83 v4
    step as ⟨e_v1598, he_v1598⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v1598 (by rw [he_v1598]; rfl) h_v1548 h_v1597 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1598, s85, hinv85, h_v1598⟩ growing hG carrying dropping h_v1548 h_v1597 he_v1598 hinv84 e_v1598 s84 v1548 v1597
    store_step with ih.eo__24str_5fflatten s85 v1598 _ hinv85 h64 (hG.rem hrem) h_v1598 as ⟨v1599, s86, hinv86, h_v1599⟩ growing hG carrying dropping h_v1598 hinv85 s85 v1598
    ite_done hinv86 hG with (eo_ite_false_rep _ hx_1494 h_v1599)
  · ite_branch hbv_1494
    ite_stuck hinv82 hG with hx_1494

set_option maxHeartbeats 3360000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_173 (n : Nat) (ih : Specs n) (s47 : Store) (v1156 v1312 v24 a0 v4 v7 v1154 v1153 v1152 : Term) {x_v1156 x_v1312 x_v24 x_a0 x_v4 x_v7 x_v1152 : Eo.Term}
    (hinv47 : s47.Inv) (h64 : Platform64) (hrem : s47.remaining ≤ n) (h_v1156 : Represents.rep s47 v1156 x_v1156) (h_v1312 : Represents.rep s47 v1312 x_v1312) (h_v24 : Represents.rep s47 v24 x_v24) (h_a0 : Represents.rep s47 a0 x_a0) (h_v4 : Represents.rep s47 v4 x_v4) (h_v7 : Represents.rep s47 v7 x_v7) (h_v1154 : Represents.rep s47 v1154 (Eo.Term.UOp Eo.UserOp._at_purify)) (h_v1153 : Represents.rep s47 v1153 (Eo.Term.UOp Eo.UserOp.str_concat)) (h_v1152 : Represents.rep s47 v1152 x_v1152) (hn_v1156 : x_v1156 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    more_173_eo__24eo_5fprog_5fconcat_5fcprop s47 v1156 v1312 v24 a0 v4 v7 v1154 v1153 v1152 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_apply x_v1152 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.__eo_mk_apply x_v1156 x_v1312) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_173_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s47
  store_step with Store.apply_mk_rep s47 v1156 v1312 _ _ hinv47 h64 h_v1156 h_v1312 as ⟨v1313, s48, hinv48, h_v1313⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 dropping h_v1156 h_v1312 hinv47 s47 v1156 v1312
  store_step with CtorSpec.eo__2d.constant s48 hinv48 h64 as ⟨v1314, s49, hinv49, h_v1314⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1313 dropping hinv48 s48
  store_step with CtorSpec.eo_str_2elen.constant s49 hinv49 h64 as ⟨v1315, s50, hinv50, h_v1315⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1313 h_v1314 dropping hinv49 s49
  store_step with Store.apply_rep s50 v1315 v24 _ _ hinv50 h64 h_v1315 h_v24 (by ns_tac) (by ns_tac) as ⟨v1316, s51, hinv51, h_v1316⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1314 dropping h_v1315 h_v24 hinv50 s50 v1315 v24
  store_step with Store.apply_rep s51 v1314 v1316 _ _ hinv51 h64 h_v1314 h_v1316 (by ns_tac) (by ns_tac) as ⟨v1317, s52, hinv52, h_v1317⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 dropping h_v1314 h_v1316 hinv51 s51 v1314 v1316
  store_step with CtorSpec.eo_str_2elen.constant s52 hinv52 h64 as ⟨v1318, s53, hinv53, h_v1318⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2esubstr.constant s53 hinv53 h64 as ⟨v1319, s54, hinv54, h_v1319⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping hinv53 s53
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s54 hinv54 h64 as ⟨v1320, s55, hinv55, h_v1320⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 dropping hinv54 s54
  have h_ite_v1327 := (show if_137_eo__24eo_5fprog_5fconcat_5fcprop s55 a0 v4 ⦃ r s' => s'.Inv ∧ s55.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_137_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s55
    rcases Store.boolean_value_term h_a0 with ⟨hx_1321, hbv_1321⟩ | ⟨hx_1321, hbv_1321⟩ | ⟨hx_1321, hbv_1321⟩
    · ite_branch hbv_1321
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s55 hinv55 h64 as ⟨v1321, s56, hinv56, h_v1321⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v1322, s57, hinv57, h_v1322⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1321 dropping
      step as ⟨e_v1323, he_v1323⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s57 e_v1323 (by rw [he_v1323]; rfl) h_v1322 h_v4 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1323, s58, hinv58, h_v1323⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1321 dropping h_v1322 he_v1323 e_v1323 v1322
      step as ⟨e_v1324, he_v1324⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s58 e_v1324 (by rw [he_v1324]; rfl) h_v1321 h_v1323 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1324, s59, hinv59, h_v1324⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_v1321 h_v1323 he_v1324 e_v1324 v1321 v1323
      ite_done hinv59 hG with (eo_ite_true_rep _ hx_1321 h_v1324)
    · ite_branch hbv_1321
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s55 hinv55 h64 as ⟨v1325, s56, hinv56, h_v1325⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping
      step as ⟨e_v1326, he_v1326⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s56 e_v1326 (by rw [he_v1326]; rfl) h_v1325 h_v4 hinv56 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1326, s57, hinv57, h_v1326⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_v1325 he_v1326 e_v1326 v1325
      ite_done hinv57 hG with (eo_ite_false_rep _ hx_1321 h_v1326)
    · ite_branch hbv_1321
      ite_stuck hinv55 hG with hx_1321)
  store_step with h_ite_v1327 as ⟨v1327, s56, hinv56, h_v1327⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_ite_v1327 hinv55 s55
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s56 0#u32 (0) (by rfl) hinv56 h64 as ⟨v1328, s57, hinv57, h_v1328⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1327 dropping hinv56 s56
  step as ⟨e_v1329, he_v1329⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s57 e_v1329 (by rw [he_v1329]; rfl) h_v1320 h_v1327 h_v1328 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1329, s58, hinv58, h_v1329⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 dropping h_v1320 h_v1327 h_v1328 he_v1329 hinv57 e_v1329 s57 v1320 v1327 v1328
  store_step with Store.apply_mk_rep s58 v1319 v1329 _ _ hinv58 h64 h_v1319 h_v1329 as ⟨v1330, s59, hinv59, h_v1330⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1319 h_v1329 hinv58 s58 v1319 v1329
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s59 0#u32 (0) (by rfl) hinv59 h64 as ⟨v1331, s60, hinv60, h_v1331⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1330 dropping hinv59 s59
  store_step with Store.apply_mk_rep s60 v1330 v1331 _ _ hinv60 h64 h_v1330 h_v1331 as ⟨v1332, s61, hinv61, h_v1332⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1330 h_v1331 hinv60 s60 v1330 v1331
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s61 1#u32 (1) (by rfl) hinv61 h64 as ⟨v1333, s62, hinv62, h_v1333⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 dropping hinv61 s61
  have h_ite_v1440 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1440 n ih s62 a0 v4 hinv62 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
  store_step with h_ite_v1440 as ⟨v1440, s63, hinv63, h_v1440⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_ite_v1440 hinv62 s62
  have h_ite_v1469 := (show if_153_eo__24eo_5fprog_5fconcat_5fcprop s63 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s63.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_153_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s63
    rcases Store.boolean_value_term h_a0 with ⟨hx_1441, hbv_1441⟩ | ⟨hx_1441, hbv_1441⟩ | ⟨hx_1441, hbv_1441⟩
    · ite_branch hbv_1441
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1441, s64, hinv64, h_v1441⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1442, s65, hinv65, h_v1442⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1443, s66, hinv66, h_v1443⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 dropping
      have h_ite_v1450 := (show if_151_eo__24eo_5fprog_5fconcat_5fcprop s66 a0 v7 ⦃ r s' => s'.Inv ∧ s66.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_151_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s66
        rcases Store.boolean_value_term h_a0 with ⟨hx_1444, hbv_1444⟩ | ⟨hx_1444, hbv_1444⟩ | ⟨hx_1444, hbv_1444⟩
        · ite_branch hbv_1444
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1444, s67, hinv67, h_v1444⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v1445, s68, hinv68, h_v1445⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 h_v1444 dropping
          step as ⟨e_v1446, he_v1446⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v1446 (by rw [he_v1446]; rfl) h_v1445 h_v7 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1446, s69, hinv69, h_v1446⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 h_v1444 dropping h_v1445 he_v1446 e_v1446 v1445
          step as ⟨e_v1447, he_v1447⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s69 e_v1447 (by rw [he_v1447]; rfl) h_v1444 h_v1446 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1447, s70, hinv70, h_v1447⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping h_v1444 h_v1446 he_v1447 e_v1447 v1444 v1446
          ite_done hinv70 hG with (eo_ite_true_rep _ hx_1444 h_v1447)
        · ite_branch hbv_1444
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1448, s67, hinv67, h_v1448⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping
          step as ⟨e_v1449, he_v1449⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1449 (by rw [he_v1449]; rfl) h_v1448 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1449, s68, hinv68, h_v1449⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping h_v1448 he_v1449 e_v1449 v1448
          ite_done hinv68 hG with (eo_ite_false_rep _ hx_1444 h_v1449)
        · ite_branch hbv_1444
          ite_stuck hinv66 hG with hx_1444)
      store_step with h_ite_v1450 as ⟨v1450, s67, hinv67, h_v1450⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping h_ite_v1450
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by rfl) hinv67 h64 as ⟨v1451, s68, hinv68, h_v1451⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 h_v1450 dropping
      step as ⟨e_v1452, he_v1452⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1452 (by rw [he_v1452]; rfl) h_v1443 h_v1450 h_v1451 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1452, s69, hinv69, h_v1452⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 dropping h_v1443 h_v1450 h_v1451 he_v1452 e_v1452 v1443 v1450 v1451
      step as ⟨e_v1453, he_v1453⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s69 e_v1453 (by rw [he_v1453]; rfl) h_v1442 h_v1452 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1453, s70, hinv70, h_v1453⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 dropping h_v1442 h_v1452 he_v1453 e_v1453 v1442 v1452
      store_step with ih.eo__24str_5fflatten s70 v1453 _ hinv70 h64 (hG.rem hrem) h_v1453 as ⟨v1454, s71, hinv71, h_v1454⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 dropping h_v1453 v1453
      step as ⟨e_v1455, he_v1455⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1455 (by rw [he_v1455]; rfl) h_v1441 h_v1454 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1455, s72, hinv72, h_v1455⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_v1441 h_v1454 he_v1455 e_v1455 v1441 v1454
      ite_done hinv72 hG with (eo_ite_true_rep _ hx_1441 h_v1455)
    · ite_branch hbv_1441
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1456, s64, hinv64, h_v1456⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1457, s65, hinv65, h_v1457⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 dropping
      have h_ite_v1464 := (show if_152_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v7 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_152_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s65
        rcases Store.boolean_value_term h_a0 with ⟨hx_1458, hbv_1458⟩ | ⟨hx_1458, hbv_1458⟩ | ⟨hx_1458, hbv_1458⟩
        · ite_branch hbv_1458
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1458, s66, hinv66, h_v1458⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1459, s67, hinv67, h_v1459⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 h_v1458 dropping
          step as ⟨e_v1460, he_v1460⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1460 (by rw [he_v1460]; rfl) h_v1459 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1460, s68, hinv68, h_v1460⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 h_v1458 dropping h_v1459 he_v1460 e_v1460 v1459
          step as ⟨e_v1461, he_v1461⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1461 (by rw [he_v1461]; rfl) h_v1458 h_v1460 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1461, s69, hinv69, h_v1461⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping h_v1458 h_v1460 he_v1461 e_v1461 v1458 v1460
          ite_done hinv69 hG with (eo_ite_true_rep _ hx_1458 h_v1461)
        · ite_branch hbv_1458
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1462, s66, hinv66, h_v1462⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping
          step as ⟨e_v1463, he_v1463⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1463 (by rw [he_v1463]; rfl) h_v1462 h_v7 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1463, s67, hinv67, h_v1463⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping h_v1462 he_v1463 e_v1463 v1462
          ite_done hinv67 hG with (eo_ite_false_rep _ hx_1458 h_v1463)
        · ite_branch hbv_1458
          ite_stuck hinv65 hG with hx_1458)
      store_step with h_ite_v1464 as ⟨v1464, s66, hinv66, h_v1464⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping h_ite_v1464
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s66 1#u32 (1) (by rfl) hinv66 h64 as ⟨v1465, s67, hinv67, h_v1465⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 h_v1464 dropping
      step as ⟨e_v1466, he_v1466⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1466 (by rw [he_v1466]; rfl) h_v1457 h_v1464 h_v1465 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1466, s68, hinv68, h_v1466⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 dropping h_v1457 h_v1464 h_v1465 he_v1466 e_v1466 v1457 v1464 v1465
      step as ⟨e_v1467, he_v1467⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v1467 (by rw [he_v1467]; rfl) h_v1456 h_v1466 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1467, s69, hinv69, h_v1467⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_v1456 h_v1466 he_v1467 e_v1467 v1456 v1466
      store_step with ih.eo__24str_5fflatten s69 v1467 _ hinv69 h64 (hG.rem hrem) h_v1467 as ⟨v1468, s70, hinv70, h_v1468⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_v1467 v1467
      ite_done hinv70 hG with (eo_ite_false_rep _ hx_1441 h_v1468)
    · ite_branch hbv_1441
      ite_stuck hinv63 hG with hx_1441)
  store_step with h_ite_v1469 as ⟨v1469, s64, hinv64, h_v1469⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_ite_v1469 hinv63 s63
  store_step with ih.eo__24str_5foverlap_5frec s64 v1440 v1469 _ _ hinv64 h64 (hG.rem hrem) h_v1440 h_v1469 as ⟨v1470, s65, hinv65, h_v1470⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_v1440 h_v1469 hinv64 s64 v1440 v1469
  step as ⟨e_v1471, he_v1471⟩
  store_step with Store.builtin_spec_add s65 e_v1471 (by rw [he_v1471]; rfl) h_v1333 h_v1470 hinv65 h64 as ⟨v1471, s66, hinv66, h_v1471⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 dropping h_v1333 h_v1470 he_v1471 hinv65 e_v1471 s65 v1333 v1470
  store_step with Store.apply_mk_rep s66 v1332 v1471 _ _ hinv66 h64 h_v1332 h_v1471 as ⟨v1472, s67, hinv67, h_v1472⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1332 h_v1471 hinv66 s66 v1332 v1471
  store_step with Store.apply_mk_rep s67 v1318 v1472 _ _ hinv67 h64 h_v1318 h_v1472 as ⟨v1473, s68, hinv68, h_v1473⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 dropping h_v1318 h_v1472 hinv67 s67 v1318 v1472
  store_step with Store.apply_mk_rep s68 v1317 v1473 _ _ hinv68 h64 h_v1317 h_v1473 as ⟨v1474, s69, hinv69, h_v1474⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 dropping h_v1317 h_v1473 hinv68 s68 v1317 v1473
  store_step with Store.apply_mk_rep s69 v1313 v1474 _ _ hinv69 h64 h_v1313 h_v1474 as ⟨v1475, s70, hinv70, h_v1475⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 dropping h_v1313 h_v1474 hinv69 s69 v1313 v1474
  store_step with Store.apply_mk_rep s70 v1154 v1475 _ _ hinv70 h64 h_v1154 h_v1475 as ⟨v1476, s71, hinv71, h_v1476⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 dropping h_v1154 h_v1475 hinv70 s70 v1154 v1475
  store_step with Store.apply_mk_rep s71 v1153 v1476 _ _ hinv71 h64 h_v1153 h_v1476 as ⟨v1477, s72, hinv72, h_v1477⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 dropping h_v1153 h_v1476 hinv71 s71 v1153 v1476
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v1478, s73, hinv73, h_v1478⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 dropping hinv72 s72
  store_step with CtorSpec.eo_str_2esubstr.constant s73 hinv73 h64 as ⟨v1479, s74, hinv74, h_v1479⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 dropping hinv73 s73
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v1480, s75, hinv75, h_v1480⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 dropping hinv74 s74
  have h_ite_v1487 := (show if_154_eo__24eo_5fprog_5fconcat_5fcprop s75 a0 v4 ⦃ r s' => s'.Inv ∧ s75.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_154_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s75
    rcases Store.boolean_value_term h_a0 with ⟨hx_1481, hbv_1481⟩ | ⟨hx_1481, hbv_1481⟩ | ⟨hx_1481, hbv_1481⟩
    · ite_branch hbv_1481
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v1481, s76, hinv76, h_v1481⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s76 hinv76 h64 as ⟨v1482, s77, hinv77, h_v1482⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1481 dropping
      step as ⟨e_v1483, he_v1483⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s77 e_v1483 (by rw [he_v1483]; rfl) h_v1482 h_v4 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1483, s78, hinv78, h_v1483⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1481 dropping h_v1482 he_v1483 e_v1483 v1482
      step as ⟨e_v1484, he_v1484⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s78 e_v1484 (by rw [he_v1484]; rfl) h_v1481 h_v1483 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1484, s79, hinv79, h_v1484⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_v1481 h_v1483 he_v1484 e_v1484 v1481 v1483
      ite_done hinv79 hG with (eo_ite_true_rep _ hx_1481 h_v1484)
    · ite_branch hbv_1481
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v1485, s76, hinv76, h_v1485⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping
      step as ⟨e_v1486, he_v1486⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v1486 (by rw [he_v1486]; rfl) h_v1485 h_v4 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1486, s77, hinv77, h_v1486⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_v1485 he_v1486 e_v1486 v1485
      ite_done hinv77 hG with (eo_ite_false_rep _ hx_1481 h_v1486)
    · ite_branch hbv_1481
      ite_stuck hinv75 hG with hx_1481)
  store_step with h_ite_v1487 as ⟨v1487, s76, hinv76, h_v1487⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_ite_v1487 hinv75 s75
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s76 0#u32 (0) (by rfl) hinv76 h64 as ⟨v1488, s77, hinv77, h_v1488⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1487 dropping hinv76 s76
  step as ⟨e_v1489, he_v1489⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s77 e_v1489 (by rw [he_v1489]; rfl) h_v1480 h_v1487 h_v1488 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1489, s78, hinv78, h_v1489⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 dropping h_v1480 h_v1487 h_v1488 he_v1489 hinv77 e_v1489 s77 v1480 v1487 v1488
  store_step with Store.apply_mk_rep s78 v1479 v1489 _ _ hinv78 h64 h_v1479 h_v1489 as ⟨v1490, s79, hinv79, h_v1490⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 dropping h_v1479 h_v1489 hinv78 s78 v1479 v1489
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by rfl) hinv79 h64 as ⟨v1491, s80, hinv80, h_v1491⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1490 dropping hinv79 s79
  store_step with Store.apply_mk_rep s80 v1490 v1491 _ _ hinv80 h64 h_v1490 h_v1491 as ⟨v1492, s81, hinv81, h_v1492⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 dropping h_v1490 h_v1491 hinv80 s80 v1490 v1491
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s81 1#u32 (1) (by rfl) hinv81 h64 as ⟨v1493, s82, hinv82, h_v1493⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 dropping hinv81 s81
  have h_ite_v1600 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1600 n ih s82 a0 v4 hinv82 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
  store_step with h_ite_v1600 as ⟨v1600, s83, hinv83, h_v1600⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_ite_v1600 h_v4 hinv82 s82 v4
  have h_ite_v1629 := (show if_170_eo__24eo_5fprog_5fconcat_5fcprop s83 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s83.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_170_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s83
    rcases Store.boolean_value_term h_a0 with ⟨hx_1601, hbv_1601⟩ | ⟨hx_1601, hbv_1601⟩ | ⟨hx_1601, hbv_1601⟩
    · ite_branch hbv_1601
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1601, s84, hinv84, h_v1601⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1602, s85, hinv85, h_v1602⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1603, s86, hinv86, h_v1603⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 dropping
      have h_ite_v1610 := (show if_168_eo__24eo_5fprog_5fconcat_5fcprop s86 a0 v7 ⦃ r s' => s'.Inv ∧ s86.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_168_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s86
        rcases Store.boolean_value_term h_a0 with ⟨hx_1604, hbv_1604⟩ | ⟨hx_1604, hbv_1604⟩ | ⟨hx_1604, hbv_1604⟩
        · ite_branch hbv_1604
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1604, s87, hinv87, h_v1604⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s87 hinv87 h64 as ⟨v1605, s88, hinv88, h_v1605⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 h_v1604 dropping
          step as ⟨e_v1606, he_v1606⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s88 e_v1606 (by rw [he_v1606]; rfl) h_v1605 h_v7 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1606, s89, hinv89, h_v1606⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 h_v1604 dropping h_v1605 he_v1606 e_v1606 v1605
          step as ⟨e_v1607, he_v1607⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s89 e_v1607 (by rw [he_v1607]; rfl) h_v1604 h_v1606 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1607, s90, hinv90, h_v1607⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping h_v1604 h_v1606 he_v1607 e_v1607 v1604 v1606
          ite_done hinv90 hG with (eo_ite_true_rep _ hx_1604 h_v1607)
        · ite_branch hbv_1604
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1608, s87, hinv87, h_v1608⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping
          step as ⟨e_v1609, he_v1609⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1609 (by rw [he_v1609]; rfl) h_v1608 h_v7 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1609, s88, hinv88, h_v1609⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping h_v1608 he_v1609 e_v1609 v1608
          ite_done hinv88 hG with (eo_ite_false_rep _ hx_1604 h_v1609)
        · ite_branch hbv_1604
          ite_stuck hinv86 hG with hx_1604)
      store_step with h_ite_v1610 as ⟨v1610, s87, hinv87, h_v1610⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping h_ite_v1610
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s87 1#u32 (1) (by rfl) hinv87 h64 as ⟨v1611, s88, hinv88, h_v1611⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 h_v1610 dropping
      step as ⟨e_v1612, he_v1612⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1612 (by rw [he_v1612]; rfl) h_v1603 h_v1610 h_v1611 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1612, s89, hinv89, h_v1612⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 dropping h_v1603 h_v1610 h_v1611 he_v1612 e_v1612 v1603 v1610 v1611
      step as ⟨e_v1613, he_v1613⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s89 e_v1613 (by rw [he_v1613]; rfl) h_v1602 h_v1612 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1613, s90, hinv90, h_v1613⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 dropping h_v1602 h_v1612 he_v1613 e_v1613 v1602 v1612
      store_step with ih.eo__24str_5fflatten s90 v1613 _ hinv90 h64 (hG.rem hrem) h_v1613 as ⟨v1614, s91, hinv91, h_v1614⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 dropping h_v1613 v1613
      step as ⟨e_v1615, he_v1615⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1615 (by rw [he_v1615]; rfl) h_v1601 h_v1614 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1615, s92, hinv92, h_v1615⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_v1601 h_v1614 he_v1615 e_v1615 v1601 v1614
      ite_done hinv92 hG with (eo_ite_true_rep _ hx_1601 h_v1615)
    · ite_branch hbv_1601
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1616, s84, hinv84, h_v1616⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1617, s85, hinv85, h_v1617⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 dropping
      have h_ite_v1624 := (show if_169_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v7 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_169_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s85
        rcases Store.boolean_value_term h_a0 with ⟨hx_1618, hbv_1618⟩ | ⟨hx_1618, hbv_1618⟩ | ⟨hx_1618, hbv_1618⟩
        · ite_branch hbv_1618
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1618, s86, hinv86, h_v1618⟩ growing hG carrying h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_a0
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1619, s87, hinv87, h_v1619⟩ growing hG carrying h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 h_v1618 dropping
          step as ⟨e_v1620, he_v1620⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1620 (by rw [he_v1620]; rfl) h_v1619 h_v7 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1620, s88, hinv88, h_v1620⟩ growing hG carrying h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 h_v1618 dropping h_v1619 he_v1620 e_v1620 v1619
          step as ⟨e_v1621, he_v1621⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1621 (by rw [he_v1621]; rfl) h_v1618 h_v1620 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1621, s89, hinv89, h_v1621⟩ growing hG carrying h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_v1618 h_v1620 he_v1621 e_v1621 v1618 v1620
          ite_done hinv89 hG with (eo_ite_true_rep _ hx_1618 h_v1621)
        · ite_branch hbv_1618
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1622, s86, hinv86, h_v1622⟩ growing hG carrying h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_a0
          step as ⟨e_v1623, he_v1623⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1623 (by rw [he_v1623]; rfl) h_v1622 h_v7 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1623, s87, hinv87, h_v1623⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_v1622 h_v7 he_v1623 e_v1623 v1622 v7
          ite_done hinv87 hG with (eo_ite_false_rep _ hx_1618 h_v1623)
        · ite_branch hbv_1618
          ite_stuck hinv85 hG with hx_1618)
      store_step with h_ite_v1624 as ⟨v1624, s86, hinv86, h_v1624⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_a0 h_ite_v1624 v7
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s86 1#u32 (1) (by rfl) hinv86 h64 as ⟨v1625, s87, hinv87, h_v1625⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 h_v1624 dropping
      step as ⟨e_v1626, he_v1626⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1626 (by rw [he_v1626]; rfl) h_v1617 h_v1624 h_v1625 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1626, s88, hinv88, h_v1626⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 dropping h_v1617 h_v1624 h_v1625 he_v1626 e_v1626 v1617 v1624 v1625
      step as ⟨e_v1627, he_v1627⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s88 e_v1627 (by rw [he_v1627]; rfl) h_v1616 h_v1626 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1627, s89, hinv89, h_v1627⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_v1616 h_v1626 he_v1627 e_v1627 v1616 v1626
      store_step with ih.eo__24str_5fflatten s89 v1627 _ hinv89 h64 (hG.rem hrem) h_v1627 as ⟨v1628, s90, hinv90, h_v1628⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_v1627 v1627
      ite_done hinv90 hG with (eo_ite_false_rep _ hx_1601 h_v1628)
    · ite_branch hbv_1601
      ite_stuck hinv83 hG with hx_1601)
  store_step with h_ite_v1629 as ⟨v1629, s84, hinv84, h_v1629⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_a0 h_ite_v1629 hinv83 s83 v7
  store_step with ih.eo__24str_5foverlap_5frec s84 v1600 v1629 _ _ hinv84 h64 (hG.rem hrem) h_v1600 h_v1629 as ⟨v1630, s85, hinv85, h_v1630⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_v1600 h_v1629 hinv84 s84 v1600 v1629
  step as ⟨e_v1631, he_v1631⟩
  store_step with Store.builtin_spec_add s85 e_v1631 (by rw [he_v1631]; rfl) h_v1493 h_v1630 hinv85 h64 as ⟨v1631, s86, hinv86, h_v1631⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 dropping h_v1493 h_v1630 he_v1631 hinv85 e_v1631 s85 v1493 v1630
  store_step with Store.apply_mk_rep s86 v1492 v1631 _ _ hinv86 h64 h_v1492 h_v1631 as ⟨v1632, s87, hinv87, h_v1632⟩ growing hG carrying h_v1152 h_v1477 h_v1478 dropping h_v1492 h_v1631 hinv86 s86 v1492 v1631
  store_step with ih.eo__24eo_5ftypeof s87 v1632 _ hinv87 h64 (hG.rem hrem) h_v1632 as ⟨v1633, s88, hinv88, h_v1633⟩ growing hG carrying h_v1152 h_v1477 h_v1478 dropping h_v1632 hinv87 s87 v1632
  store_step with ih.eo__24eo_5fnil s88 v1478 v1633 _ _ hinv88 h64 (hG.rem hrem) h_v1478 h_v1633 as ⟨v1634, s89, hinv89, h_v1634⟩ growing hG carrying h_v1152 h_v1477 dropping h_v1478 h_v1633 hinv88 s88 v1478 v1633
  store_step with Store.apply_mk_rep s89 v1477 v1634 _ _ hinv89 h64 h_v1477 h_v1634 as ⟨v1635, s90, hinv90, h_v1635⟩ growing hG carrying h_v1152 dropping h_v1477 h_v1634 hinv89 s89 v1477 v1634
  store_step with Store.apply_mk_rep s90 v1152 v1635 _ _ hinv90 h64 h_v1152 h_v1635 as ⟨v1636, s91, hinv91, h_v1636⟩ growing hG carrying dropping h_v1152 h_v1635 hinv90 s90 v1152 v1635
  tail_done hinv91 hG with h_v1636

end pathos_compiled_checker
