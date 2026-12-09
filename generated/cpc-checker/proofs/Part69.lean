module
public import $PROOFS$.Head
public import $PROOFS$.Part68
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

set_option maxHeartbeats 3450000 in
/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_more_172 (n : Nat) (ih : Specs n) (s79 : Store) (a0 a1 v70 v126 : Term) {x_a0 x_a1 x_v70 x_v126 : Eo.Term}
    (hinv79 : s79.Inv) (h64 : Platform64) (hrem : s79.remaining ≤ n) (h_a0 : Represents.rep s79 a0 x_a0) (h_a1 : Represents.rep s79 a1 x_a1) (h_v70 : Represents.rep s79 v70 x_v70) (h_v126 : Represents.rep s79 v126 x_v126) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    more_172_eo__24str_5fre_5fconsume s79 a0 a1 v70 v126 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite (Eo.__eo_eq (__str_re_consume_rec x_v70 x_v126 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))) (Eo.Term.Boolean false)) (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_172_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s79
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v127, s80, hinv80, h_v127⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 dropping hinv79 s79
  store_step with Store.literal_boolean_spec s80 false hinv80 h64 as ⟨v128, s81, hinv81, h_v128⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping hinv80 s80
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v129, s82, hinv82, h_v129⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping hinv81 s81
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v130, s83, hinv83, h_v130⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping hinv82 s82
  step as ⟨e_v131, he_v131⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v131 (by rw [he_v131]; rfl) h_v130 h_a0 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v131, s84, hinv84, h_v131⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping h_v130 he_v131 hinv83 e_v131 s83 v130
  store_step with ih.eo__24str_5fflatten s84 v131 _ hinv84 h64 (hG.rem hrem) h_v131 as ⟨v132, s85, hinv85, h_v132⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping h_v131 hinv84 s84 v131
  step as ⟨e_v133, he_v133⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s85 e_v133 (by rw [he_v133]; rfl) h_v129 h_v132 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v133, s86, hinv86, h_v133⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v129 h_v132 he_v133 hinv85 e_v133 s85 v129 v132
  store_step with Store.literal_boolean_spec s86 true hinv86 h64 as ⟨v134, s87, hinv87, h_v134⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping hinv86 s86
  store_step with ih.eo__24re_5fflatten s87 v134 a1 _ _ hinv87 h64 (hG.rem hrem) h_v134 h_a1 as ⟨v135, s88, hinv88, h_v135⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping h_v134 hinv87 s87 v134
  store_step with CtorSpec.eo_str_2eto_5fre.constant s88 hinv88 h64 as ⟨v136, s89, hinv89, h_v136⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 dropping hinv88 s88
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s89 _ _ rfl hinv89 h64 as ⟨v137, s90, hinv90, h_v137⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 h_v136 dropping hinv89 s89
  store_step with Store.apply_rep s90 v136 v137 _ _ hinv90 h64 h_v136 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s91, hinv91, h_v138⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 dropping h_v136 h_v137 hinv90 s90 v136 v137
  store_step with ih.eo__24re_5frev_5fmap_5frev s91 v135 v138 _ _ hinv91 h64 (hG.rem hrem) h_v135 h_v138 as ⟨v139, s92, hinv92, h_v139⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping h_v135 h_v138 hinv91 s91 v135 v138
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s92 hinv92 h64 as ⟨v140, s93, hinv93, h_v140⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 dropping hinv92 s92
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s93 hinv93 h64 as ⟨v141, s94, hinv94, h_v141⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping hinv93 s93
  step as ⟨e_v142, he_v142⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s94 e_v142 (by rw [he_v142]; rfl) h_v141 h_a0 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v142, s95, hinv95, h_v142⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping h_v141 he_v142 hinv94 e_v142 s94 v141
  store_step with ih.eo__24str_5fflatten s95 v142 _ hinv95 h64 (hG.rem hrem) h_v142 as ⟨v143, s96, hinv96, h_v143⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping h_v142 hinv95 s95 v142
  step as ⟨e_v144, he_v144⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s96 e_v144 (by rw [he_v144]; rfl) h_v140 h_v143 hinv96 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v144, s97, hinv97, h_v144⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 dropping h_v140 h_v143 he_v144 hinv96 e_v144 s96 v140 v143
  store_step with ih.eo__24str_5fre_5fconsume_5frec s97 v133 v139 v144 _ _ _ hinv97 h64 (hG.rem hrem) h_v133 h_v139 h_v144 as ⟨v145, s98, hinv98, h_v145⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v133 h_v139 h_v144 hinv97 s97 v133 v139 v144
  store_step with ih.eo__24str_5fmembership_5fre s98 v145 _ hinv98 h64 (hG.rem hrem) h_v145 as ⟨v146, s99, hinv99, h_v146⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v145 hinv98 s98 v145
  store_step with CtorSpec.eo_str_2eto_5fre.constant s99 hinv99 h64 as ⟨v147, s100, hinv100, h_v147⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 dropping hinv99 s99
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s100 _ _ rfl hinv100 h64 as ⟨v148, s101, hinv101, h_v148⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 h_v147 dropping hinv100 s100
  store_step with Store.apply_rep s101 v147 v148 _ _ hinv101 h64 h_v147 h_v148 (by ns_tac) (by ns_tac) as ⟨v149, s102, hinv102, h_v149⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 dropping h_v147 h_v148 hinv101 s101 v147 v148
  step as ⟨e_v150, he_v150⟩
  store_step with Store.builtin_spec_eq s102 e_v150 (by rw [he_v150]; rfl) h_v146 h_v149 hinv102 h64 as ⟨v150, s103, hinv103, h_v150⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v146 h_v149 he_v150 hinv102 e_v150 s102 v146 v149
  step as ⟨e_v151, he_v151⟩
  store_step with Store.builtin_spec_not s103 e_v151 (by rw [he_v151]; rfl) h_v150 hinv103 h64 as ⟨v151, s104, hinv104, h_v151⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v150 he_v151 hinv103 e_v151 s103 v150
  step as ⟨e_v152, he_v152⟩
  store_step with Store.builtin_spec_and s104 e_v152 (by rw [he_v152]; rfl) h_v128 h_v151 hinv104 h64 as ⟨v152, s105, hinv105, h_v152⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v128 h_v151 he_v152 hinv104 e_v152 s104 v128 v151
  have h_ite_v176 := (show if_139_eo__24str_5fre_5fconsume s105 v152 a0 a1 ⦃ r s' => s'.Inv ∧ s105.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_139_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s105
    rcases Store.boolean_value_term h_v152 with ⟨hx_153, hbv_153⟩ | ⟨hx_153, hbv_153⟩ | ⟨hx_153, hbv_153⟩
    · ite_branch hbv_153
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v153, s106, hinv106, h_v153⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v152 v152
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v154, s107, hinv107, h_v154⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping
      step as ⟨e_v155, he_v155⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v155 (by rw [he_v155]; rfl) h_v154 h_a0 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v155, s108, hinv108, h_v155⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping h_v154 he_v155 e_v155 v154
      store_step with ih.eo__24str_5fflatten s108 v155 _ hinv108 h64 (hG.rem hrem) h_v155 as ⟨v156, s109, hinv109, h_v156⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping h_v155 v155
      step as ⟨e_v157, he_v157⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v157 (by rw [he_v157]; rfl) h_v153 h_v156 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v157, s110, hinv110, h_v157⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v153 h_v156 he_v157 e_v157 v153 v156
      ite_done hinv110 hG with (eo_ite_true_rep _ hx_153 h_v157)
    · ite_branch hbv_153
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v158, s106, hinv106, h_v158⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v152 v152
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v159, s107, hinv107, h_v159⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping
      step as ⟨e_v160, he_v160⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v160 (by rw [he_v160]; rfl) h_v159 h_a0 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v160, s108, hinv108, h_v160⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping h_v159 he_v160 e_v160 v159
      store_step with ih.eo__24str_5fflatten s108 v160 _ hinv108 h64 (hG.rem hrem) h_v160 as ⟨v161, s109, hinv109, h_v161⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping h_v160 v160
      step as ⟨e_v162, he_v162⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v162 (by rw [he_v162]; rfl) h_v158 h_v161 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v162, s110, hinv110, h_v162⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v158 h_v161 he_v162 e_v162 v158 v161
      store_step with Store.literal_boolean_spec s110 true hinv110 h64 as ⟨v163, s111, hinv111, h_v163⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping
      store_step with ih.eo__24re_5fflatten s111 v163 a1 _ _ hinv111 h64 (hG.rem hrem) h_v163 h_a1 as ⟨v164, s112, hinv112, h_v164⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping h_v163 v163
      store_step with CtorSpec.eo_str_2eto_5fre.constant s112 hinv112 h64 as ⟨v165, s113, hinv113, h_v165⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 dropping
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s113 _ _ rfl hinv113 h64 as ⟨v166, s114, hinv114, h_v166⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 h_v165 dropping
      store_step with Store.apply_rep s114 v165 v166 _ _ hinv114 h64 h_v165 h_v166 (by ns_tac) (by ns_tac) as ⟨v167, s115, hinv115, h_v167⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 dropping h_v165 h_v166 v165 v166
      store_step with ih.eo__24re_5frev_5fmap_5frev s115 v164 v167 _ _ hinv115 h64 (hG.rem hrem) h_v164 h_v167 as ⟨v168, s116, hinv116, h_v168⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping h_v164 h_v167 v164 v167
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v169, s117, hinv117, h_v169⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v170, s118, hinv118, h_v170⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping
      step as ⟨e_v171, he_v171⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v171 (by rw [he_v171]; rfl) h_v170 h_a0 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v171, s119, hinv119, h_v171⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping h_v170 he_v171 e_v171 v170
      store_step with ih.eo__24str_5fflatten s119 v171 _ hinv119 h64 (hG.rem hrem) h_v171 as ⟨v172, s120, hinv120, h_v172⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping h_v171 v171
      step as ⟨e_v173, he_v173⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v173 (by rw [he_v173]; rfl) h_v169 h_v172 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v173, s121, hinv121, h_v173⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 dropping h_v169 h_v172 he_v173 e_v173 v169 v172
      store_step with ih.eo__24str_5fre_5fconsume_5frec s121 v162 v168 v173 _ _ _ hinv121 h64 (hG.rem hrem) h_v162 h_v168 h_v173 as ⟨v174, s122, hinv122, h_v174⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v162 h_v168 h_v173 v162 v168 v173
      store_step with ih.eo__24str_5fmembership_5fstr s122 v174 _ hinv122 h64 (hG.rem hrem) h_v174 as ⟨v175, s123, hinv123, h_v175⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v174 v174
      ite_done hinv123 hG with (eo_ite_false_rep _ hx_153 h_v175)
    · ite_branch hbv_153
      ite_stuck hinv105 hG with hx_153)
  store_step with h_ite_v176 as ⟨v176, s106, hinv106, h_v176⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_ite_v176 h_v152 hinv105 s105 v152
  step as ⟨e_v177, he_v177⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s106 e_v177 (by rw [he_v177]; rfl) h_v127 h_v176 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s107, hinv107, h_v177⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 dropping h_v127 h_v176 he_v177 hinv106 e_v177 s106 v127 v176
  store_step with ih.eo__24str_5fre_5fconsume_5frec s107 v70 v126 v177 _ _ _ hinv107 h64 (hG.rem hrem) h_v70 h_v126 h_v177 as ⟨v178, s108, hinv108, h_v178⟩ growing hG carrying h_a0 h_a1 dropping h_v126 h_v177 h_v70 hinv107 s107 v126 v177 v70
  store_step with Store.literal_boolean_spec s108 false hinv108 h64 as ⟨v179, s109, hinv109, h_v179⟩ growing hG carrying h_a0 h_a1 h_v178 dropping hinv108 s108
  step as ⟨e_v180, he_v180⟩
  store_step with Store.builtin_spec_eq s109 e_v180 (by rw [he_v180]; rfl) h_v178 h_v179 hinv109 h64 as ⟨v180, s110, hinv110, h_v180⟩ growing hG carrying h_a0 h_a1 dropping h_v178 h_v179 he_v180 hinv109 e_v180 s109 v178 v179
  have h_ite_v512 := (show if_167_eo__24str_5fre_5fconsume s110 v180 a0 a1 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_167_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s110
    rcases Store.boolean_value_term h_v180 with ⟨hx_181, hbv_181⟩ | ⟨hx_181, hbv_181⟩ | ⟨hx_181, hbv_181⟩
    · ite_branch hbv_181
      store_step with Store.literal_boolean_spec s110 false hinv110 h64 as ⟨v181, s111, hinv111, h_v181⟩ growing hG carrying h_a0 h_a1 dropping h_v180 v180
      ite_done hinv111 hG with (eo_ite_true_rep _ hx_181 h_v181)
    · ite_branch hbv_181
      store_step with CtorSpec.eo_str_2ein_5fre.constant s110 hinv110 h64 as ⟨v182, s111, hinv111, h_v182⟩ growing hG carrying h_a0 h_a1 dropping h_v180 v180
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v183, s112, hinv112, h_v183⟩ growing hG carrying h_a0 h_a1 h_v182 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v184, s113, hinv113, h_v184⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping hinv112 s112
      store_step with Store.literal_boolean_spec s113 false hinv113 h64 as ⟨v185, s114, hinv114, h_v185⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping hinv113 s113
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s114 hinv114 h64 as ⟨v186, s115, hinv115, h_v186⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping hinv114 s114
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s115 hinv115 h64 as ⟨v187, s116, hinv116, h_v187⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping hinv115 s115
      step as ⟨e_v188, he_v188⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s116 e_v188 (by rw [he_v188]; rfl) h_v187 h_a0 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v188, s117, hinv117, h_v188⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping h_v187 he_v188 hinv116 e_v188 s116 v187
      store_step with ih.eo__24str_5fflatten s117 v188 _ hinv117 h64 (hG.rem hrem) h_v188 as ⟨v189, s118, hinv118, h_v189⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping h_v188 hinv117 s117 v188
      step as ⟨e_v190, he_v190⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s118 e_v190 (by rw [he_v190]; rfl) h_v186 h_v189 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v190, s119, hinv119, h_v190⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v186 h_v189 he_v190 hinv118 e_v190 s118 v186 v189
      store_step with Store.literal_boolean_spec s119 true hinv119 h64 as ⟨v191, s120, hinv120, h_v191⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping hinv119 s119
      store_step with ih.eo__24re_5fflatten s120 v191 a1 _ _ hinv120 h64 (hG.rem hrem) h_v191 h_a1 as ⟨v192, s121, hinv121, h_v192⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping h_v191 hinv120 s120 v191
      store_step with CtorSpec.eo_str_2eto_5fre.constant s121 hinv121 h64 as ⟨v193, s122, hinv122, h_v193⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 dropping hinv121 s121
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s122 _ _ rfl hinv122 h64 as ⟨v194, s123, hinv123, h_v194⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 h_v193 dropping hinv122 s122
      store_step with Store.apply_rep s123 v193 v194 _ _ hinv123 h64 h_v193 h_v194 (by ns_tac) (by ns_tac) as ⟨v195, s124, hinv124, h_v195⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 dropping h_v193 h_v194 hinv123 s123 v193 v194
      store_step with ih.eo__24re_5frev_5fmap_5frev s124 v192 v195 _ _ hinv124 h64 (hG.rem hrem) h_v192 h_v195 as ⟨v196, s125, hinv125, h_v196⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping h_v192 h_v195 hinv124 s124 v192 v195
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s125 hinv125 h64 as ⟨v197, s126, hinv126, h_v197⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 dropping hinv125 s125
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s126 hinv126 h64 as ⟨v198, s127, hinv127, h_v198⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping hinv126 s126
      step as ⟨e_v199, he_v199⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s127 e_v199 (by rw [he_v199]; rfl) h_v198 h_a0 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v199, s128, hinv128, h_v199⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping h_v198 he_v199 hinv127 e_v199 s127 v198
      store_step with ih.eo__24str_5fflatten s128 v199 _ hinv128 h64 (hG.rem hrem) h_v199 as ⟨v200, s129, hinv129, h_v200⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping h_v199 hinv128 s128 v199
      step as ⟨e_v201, he_v201⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s129 e_v201 (by rw [he_v201]; rfl) h_v197 h_v200 hinv129 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v201, s130, hinv130, h_v201⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 dropping h_v197 h_v200 he_v201 hinv129 e_v201 s129 v197 v200
      store_step with ih.eo__24str_5fre_5fconsume_5frec s130 v190 v196 v201 _ _ _ hinv130 h64 (hG.rem hrem) h_v190 h_v196 h_v201 as ⟨v202, s131, hinv131, h_v202⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v190 h_v196 h_v201 hinv130 s130 v190 v196 v201
      store_step with ih.eo__24str_5fmembership_5fre s131 v202 _ hinv131 h64 (hG.rem hrem) h_v202 as ⟨v203, s132, hinv132, h_v203⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v202 hinv131 s131 v202
      store_step with CtorSpec.eo_str_2eto_5fre.constant s132 hinv132 h64 as ⟨v204, s133, hinv133, h_v204⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 dropping hinv132 s132
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s133 _ _ rfl hinv133 h64 as ⟨v205, s134, hinv134, h_v205⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 h_v204 dropping hinv133 s133
      store_step with Store.apply_rep s134 v204 v205 _ _ hinv134 h64 h_v204 h_v205 (by ns_tac) (by ns_tac) as ⟨v206, s135, hinv135, h_v206⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 dropping h_v204 h_v205 hinv134 s134 v204 v205
      step as ⟨e_v207, he_v207⟩
      store_step with Store.builtin_spec_eq s135 e_v207 (by rw [he_v207]; rfl) h_v203 h_v206 hinv135 h64 as ⟨v207, s136, hinv136, h_v207⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v203 h_v206 he_v207 hinv135 e_v207 s135 v203 v206
      step as ⟨e_v208, he_v208⟩
      store_step with Store.builtin_spec_not s136 e_v208 (by rw [he_v208]; rfl) h_v207 hinv136 h64 as ⟨v208, s137, hinv137, h_v208⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v207 he_v208 hinv136 e_v208 s136 v207
      step as ⟨e_v209, he_v209⟩
      store_step with Store.builtin_spec_and s137 e_v209 (by rw [he_v209]; rfl) h_v185 h_v208 hinv137 h64 as ⟨v209, s138, hinv138, h_v209⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v185 h_v208 he_v209 hinv137 e_v209 s137 v185 v208
      have h_ite_v233 := (show if_141_eo__24str_5fre_5fconsume s138 v209 a0 a1 ⦃ r s' => s'.Inv ∧ s138.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_141_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s138
        rcases Store.boolean_value_term h_v209 with ⟨hx_210, hbv_210⟩ | ⟨hx_210, hbv_210⟩ | ⟨hx_210, hbv_210⟩
        · ite_branch hbv_210
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v210, s139, hinv139, h_v210⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v209 v209
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v211, s140, hinv140, h_v211⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v210 dropping
          step as ⟨e_v212, he_v212⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v212 (by rw [he_v212]; rfl) h_v211 h_a0 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v212, s141, hinv141, h_v212⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v210 dropping h_v211 he_v212 e_v212 v211
          store_step with ih.eo__24str_5fflatten s141 v212 _ hinv141 h64 (hG.rem hrem) h_v212 as ⟨v213, s142, hinv142, h_v213⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v210 dropping h_v212 v212
          step as ⟨e_v214, he_v214⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v214 (by rw [he_v214]; rfl) h_v210 h_v213 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v214, s143, hinv143, h_v214⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v210 h_v213 he_v214 e_v214 v210 v213
          ite_done hinv143 hG with (eo_ite_true_rep _ hx_210 h_v214)
        · ite_branch hbv_210
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v215, s139, hinv139, h_v215⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v209 v209
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v216, s140, hinv140, h_v216⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v215 dropping
          step as ⟨e_v217, he_v217⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v217 (by rw [he_v217]; rfl) h_v216 h_a0 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v217, s141, hinv141, h_v217⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v215 dropping h_v216 he_v217 e_v217 v216
          store_step with ih.eo__24str_5fflatten s141 v217 _ hinv141 h64 (hG.rem hrem) h_v217 as ⟨v218, s142, hinv142, h_v218⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v215 dropping h_v217 v217
          step as ⟨e_v219, he_v219⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v219 (by rw [he_v219]; rfl) h_v215 h_v218 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v219, s143, hinv143, h_v219⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v215 h_v218 he_v219 e_v219 v215 v218
          store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v220, s144, hinv144, h_v220⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 dropping
          store_step with ih.eo__24re_5fflatten s144 v220 a1 _ _ hinv144 h64 (hG.rem hrem) h_v220 h_a1 as ⟨v221, s145, hinv145, h_v221⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 dropping h_v220 v220
          store_step with CtorSpec.eo_str_2eto_5fre.constant s145 hinv145 h64 as ⟨v222, s146, hinv146, h_v222⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v221 dropping
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s146 _ _ rfl hinv146 h64 as ⟨v223, s147, hinv147, h_v223⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v221 h_v222 dropping
          store_step with Store.apply_rep s147 v222 v223 _ _ hinv147 h64 h_v222 h_v223 (by ns_tac) (by ns_tac) as ⟨v224, s148, hinv148, h_v224⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v221 dropping h_v222 h_v223 hinv147 s147 v222 v223
          store_step with ih.eo__24re_5frev_5fmap_5frev s148 v221 v224 _ _ hinv148 h64 (hG.rem hrem) h_v221 h_v224 as ⟨v225, s149, hinv149, h_v225⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 dropping h_v221 h_v224 hinv148 s148 v221 v224
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s149 hinv149 h64 as ⟨v226, s150, hinv150, h_v226⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 dropping hinv149 s149
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s150 hinv150 h64 as ⟨v227, s151, hinv151, h_v227⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 h_v226 dropping hinv150 s150
          step as ⟨e_v228, he_v228⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s151 e_v228 (by rw [he_v228]; rfl) h_v227 h_a0 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v228, s152, hinv152, h_v228⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 h_v226 dropping h_v227 he_v228 hinv151 e_v228 s151 v227
          store_step with ih.eo__24str_5fflatten s152 v228 _ hinv152 h64 (hG.rem hrem) h_v228 as ⟨v229, s153, hinv153, h_v229⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 h_v226 dropping h_v228 hinv152 s152 v228
          step as ⟨e_v230, he_v230⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s153 e_v230 (by rw [he_v230]; rfl) h_v226 h_v229 hinv153 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v230, s154, hinv154, h_v230⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 dropping h_v226 h_v229 he_v230 hinv153 e_v230 s153 v226 v229
          store_step with ih.eo__24str_5fre_5fconsume_5frec s154 v219 v225 v230 _ _ _ hinv154 h64 (hG.rem hrem) h_v219 h_v225 h_v230 as ⟨v231, s155, hinv155, h_v231⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v219 h_v225 h_v230 hinv154 s154 v219 v225 v230
          store_step with ih.eo__24str_5fmembership_5fstr s155 v231 _ hinv155 h64 (hG.rem hrem) h_v231 as ⟨v232, s156, hinv156, h_v232⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v231 hinv155 s155 v231
          ite_done hinv156 hG with (eo_ite_false_rep _ hx_210 h_v232)
        · ite_branch hbv_210
          ite_stuck hinv138 hG with hx_210)
      store_step with h_ite_v233 as ⟨v233, s139, hinv139, h_v233⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_ite_v233 h_v209 hinv138 s138 v209
      step as ⟨e_v234, he_v234⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s139 e_v234 (by rw [he_v234]; rfl) h_v184 h_v233 hinv139 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v234, s140, hinv140, h_v234⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v184 h_v233 he_v234 hinv139 e_v234 s139 v184 v233
      store_step with Store.literal_boolean_spec s140 true hinv140 h64 as ⟨v235, s141, hinv141, h_v235⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping hinv140 s140
      store_step with Store.literal_boolean_spec s141 false hinv141 h64 as ⟨v236, s142, hinv142, h_v236⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping hinv141 s141
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s142 hinv142 h64 as ⟨v237, s143, hinv143, h_v237⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping hinv142 s142
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s143 hinv143 h64 as ⟨v238, s144, hinv144, h_v238⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping hinv143 s143
      step as ⟨e_v239, he_v239⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s144 e_v239 (by rw [he_v239]; rfl) h_v238 h_a0 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v239, s145, hinv145, h_v239⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping h_v238 he_v239 hinv144 e_v239 s144 v238
      store_step with ih.eo__24str_5fflatten s145 v239 _ hinv145 h64 (hG.rem hrem) h_v239 as ⟨v240, s146, hinv146, h_v240⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping h_v239 hinv145 s145 v239
      tail_step with case_1_eo__24str_5fre_5fconsume_more_154 n ih s146 v237 v240 a1 a0 v236 v235 v234 v183 v182 hinv146 h64 (hG.rem hrem) h_v237 h_v240 h_a1 h_a0 h_v236 h_v235 h_v234 h_v183 h_v182 hn_a1 hn_a0 (by ns_tac) (by ns_tac) unfolding more_154_eo__24str_5fre_5fconsume as ⟨v511, s300, hinv300, h_v511⟩ growing hG
      ite_done hinv300 hG with (eo_ite_false_rep _ hx_181 h_v511)
    · ite_branch hbv_181
      ite_stuck hinv110 hG with hx_181)
  store_step with h_ite_v512 as ⟨v512, s111, hinv111, h_v512⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v512 h_v180 hinv110 s110 v180
  tail_done hinv111 hG with h_v512

set_option maxHeartbeats 3840000 in
theorem case_1_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s2 e_v2 (by rw [he_v2]; rfl) h_v1 h_a0 hinv2 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  store_step with ih.eo__24str_5fflatten s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s4 e_v4 (by rw [he_v4]; rfl) h_v0 h_v3 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 he_v4 hinv4 e_v4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with ih.eo__24re_5fflatten s6 v5 a1 _ _ hinv6 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo_str_2eto_5fre.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping hinv7 s7
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with ih.eo__24re_5frev_5fmap_5frev s10 v6 v9 _ _ hinv10 h64 (hG.rem hrem) h_v6 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v6 h_v9 hinv10 s10 v6 v9
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping hinv12 s12
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s13 e_v13 (by rw [he_v13]; rfl) h_v12 h_a0 hinv13 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v12 he_v13 hinv13 e_v13 s13 v12
  store_step with ih.eo__24str_5fflatten s14 v13 _ hinv14 h64 (hG.rem hrem) h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v13 hinv14 s14 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s15 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 dropping h_v11 h_v14 he_v15 hinv15 e_v15 s15 v11 v14
  store_step with ih.eo__24str_5fre_5fconsume_5frec s16 v4 v10 v15 _ _ _ hinv16 h64 (hG.rem hrem) h_v4 h_v10 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 dropping h_v10 h_v15 h_v4 hinv16 s16 v10 v15 v4
  store_step with Store.literal_boolean_spec s17 false hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v16 dropping hinv17 s17
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_eq s18 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v16 h_v17 he_v18 hinv18 e_v18 s18 v16 v17
  have h_ite_v513 := (show if_175_eo__24str_5fre_5fconsume s19 v18 a0 a1 ⦃ r s' => s'.Inv ∧ s19.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_175_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s19
    rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
    · ite_branch hbv_19
      store_step with Store.literal_boolean_spec s19 false hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 dropping h_v18 v18
      ite_done hinv20 hG with (eo_ite_true_rep _ hx_19 h_v19)
    · ite_branch hbv_19
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s19 hinv19 h64 as ⟨v20, s20, hinv20, h_v20⟩ growing hG carrying h_a0 h_a1 dropping h_v18 v18
      store_step with Store.literal_boolean_spec s20 false hinv20 h64 as ⟨v21, s21, hinv21, h_v21⟩ growing hG carrying h_a0 h_a1 h_v20 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v22, s22, hinv22, h_v22⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping hinv21 s21
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v23, s23, hinv23, h_v23⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping hinv22 s22
      step as ⟨e_v24, he_v24⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v24 (by rw [he_v24]; rfl) h_v23 h_a0 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v24, s24, hinv24, h_v24⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping h_v23 he_v24 hinv23 e_v24 s23 v23
      store_step with ih.eo__24str_5fflatten s24 v24 _ hinv24 h64 (hG.rem hrem) h_v24 as ⟨v25, s25, hinv25, h_v25⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping h_v24 hinv24 s24 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s25 e_v26 (by rw [he_v26]; rfl) h_v22 h_v25 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v26, s26, hinv26, h_v26⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v22 h_v25 he_v26 hinv25 e_v26 s25 v22 v25
      store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v27, s27, hinv27, h_v27⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping hinv26 s26
      store_step with ih.eo__24re_5fflatten s27 v27 a1 _ _ hinv27 h64 (hG.rem hrem) h_v27 h_a1 as ⟨v28, s28, hinv28, h_v28⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping h_v27 hinv27 s27 v27
      store_step with CtorSpec.eo_str_2eto_5fre.constant s28 hinv28 h64 as ⟨v29, s29, hinv29, h_v29⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 dropping hinv28 s28
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s29 _ _ rfl hinv29 h64 as ⟨v30, s30, hinv30, h_v30⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 h_v29 dropping hinv29 s29
      store_step with Store.apply_rep s30 v29 v30 _ _ hinv30 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s31, hinv31, h_v31⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 dropping h_v29 h_v30 hinv30 s30 v29 v30
      store_step with ih.eo__24re_5frev_5fmap_5frev s31 v28 v31 _ _ hinv31 h64 (hG.rem hrem) h_v28 h_v31 as ⟨v32, s32, hinv32, h_v32⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping h_v28 h_v31 hinv31 s31 v28 v31
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v33, s33, hinv33, h_v33⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 dropping hinv32 s32
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s33 hinv33 h64 as ⟨v34, s34, hinv34, h_v34⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping hinv33 s33
      step as ⟨e_v35, he_v35⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s34 e_v35 (by rw [he_v35]; rfl) h_v34 h_a0 hinv34 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v35, s35, hinv35, h_v35⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping h_v34 he_v35 hinv34 e_v35 s34 v34
      store_step with ih.eo__24str_5fflatten s35 v35 _ hinv35 h64 (hG.rem hrem) h_v35 as ⟨v36, s36, hinv36, h_v36⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping h_v35 hinv35 s35 v35
      step as ⟨e_v37, he_v37⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s36 e_v37 (by rw [he_v37]; rfl) h_v33 h_v36 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v37, s37, hinv37, h_v37⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 dropping h_v33 h_v36 he_v37 hinv36 e_v37 s36 v33 v36
      store_step with ih.eo__24str_5fre_5fconsume_5frec s37 v26 v32 v37 _ _ _ hinv37 h64 (hG.rem hrem) h_v26 h_v32 h_v37 as ⟨v38, s38, hinv38, h_v38⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v26 h_v32 h_v37 hinv37 s37 v26 v32 v37
      store_step with ih.eo__24str_5fmembership_5fre s38 v38 _ hinv38 h64 (hG.rem hrem) h_v38 as ⟨v39, s39, hinv39, h_v39⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v38 hinv38 s38 v38
      store_step with CtorSpec.eo_str_2eto_5fre.constant s39 hinv39 h64 as ⟨v40, s40, hinv40, h_v40⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 dropping hinv39 s39
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s40 _ _ rfl hinv40 h64 as ⟨v41, s41, hinv41, h_v41⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 h_v40 dropping hinv40 s40
      store_step with Store.apply_rep s41 v40 v41 _ _ hinv41 h64 h_v40 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s42, hinv42, h_v42⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 dropping h_v40 h_v41 hinv41 s41 v40 v41
      step as ⟨e_v43, he_v43⟩
      store_step with Store.builtin_spec_eq s42 e_v43 (by rw [he_v43]; rfl) h_v39 h_v42 hinv42 h64 as ⟨v43, s43, hinv43, h_v43⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v39 h_v42 he_v43 hinv42 e_v43 s42 v39 v42
      step as ⟨e_v44, he_v44⟩
      store_step with Store.builtin_spec_not s43 e_v44 (by rw [he_v44]; rfl) h_v43 hinv43 h64 as ⟨v44, s44, hinv44, h_v44⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v43 he_v44 hinv43 e_v44 s43 v43
      step as ⟨e_v45, he_v45⟩
      store_step with Store.builtin_spec_and s44 e_v45 (by rw [he_v45]; rfl) h_v21 h_v44 hinv44 h64 as ⟨v45, s45, hinv45, h_v45⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v21 h_v44 he_v45 hinv44 e_v45 s44 v21 v44
      have h_ite_v69 := (show if_135_eo__24str_5fre_5fconsume s45 v45 a0 a1 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_135_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s45
        rcases Store.boolean_value_term h_v45 with ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩
        · ite_branch hbv_46
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v46, s46, hinv46, h_v46⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v45 v45
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v47, s47, hinv47, h_v47⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping
          step as ⟨e_v48, he_v48⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v48 (by rw [he_v48]; rfl) h_v47 h_a0 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v48, s48, hinv48, h_v48⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping h_v47 he_v48 e_v48 v47
          store_step with ih.eo__24str_5fflatten s48 v48 _ hinv48 h64 (hG.rem hrem) h_v48 as ⟨v49, s49, hinv49, h_v49⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping h_v48 v48
          step as ⟨e_v50, he_v50⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v50 (by rw [he_v50]; rfl) h_v46 h_v49 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v50, s50, hinv50, h_v50⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v46 h_v49 he_v50 e_v50 v46 v49
          ite_done hinv50 hG with (eo_ite_true_rep _ hx_46 h_v50)
        · ite_branch hbv_46
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v51, s46, hinv46, h_v51⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v45 v45
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v52, s47, hinv47, h_v52⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping
          step as ⟨e_v53, he_v53⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v53 (by rw [he_v53]; rfl) h_v52 h_a0 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v53, s48, hinv48, h_v53⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping h_v52 he_v53 e_v53 v52
          store_step with ih.eo__24str_5fflatten s48 v53 _ hinv48 h64 (hG.rem hrem) h_v53 as ⟨v54, s49, hinv49, h_v54⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping h_v53 v53
          step as ⟨e_v55, he_v55⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v55 (by rw [he_v55]; rfl) h_v51 h_v54 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s50, hinv50, h_v55⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v51 h_v54 he_v55 e_v55 v51 v54
          store_step with Store.literal_boolean_spec s50 true hinv50 h64 as ⟨v56, s51, hinv51, h_v56⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping
          store_step with ih.eo__24re_5fflatten s51 v56 a1 _ _ hinv51 h64 (hG.rem hrem) h_v56 h_a1 as ⟨v57, s52, hinv52, h_v57⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping h_v56 v56
          store_step with CtorSpec.eo_str_2eto_5fre.constant s52 hinv52 h64 as ⟨v58, s53, hinv53, h_v58⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 dropping
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s53 _ _ rfl hinv53 h64 as ⟨v59, s54, hinv54, h_v59⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 h_v58 dropping
          store_step with Store.apply_rep s54 v58 v59 _ _ hinv54 h64 h_v58 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s55, hinv55, h_v60⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 dropping h_v58 h_v59 v58 v59
          store_step with ih.eo__24re_5frev_5fmap_5frev s55 v57 v60 _ _ hinv55 h64 (hG.rem hrem) h_v57 h_v60 as ⟨v61, s56, hinv56, h_v61⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping h_v57 h_v60 v57 v60
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v62, s57, hinv57, h_v62⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v63, s58, hinv58, h_v63⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping
          step as ⟨e_v64, he_v64⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s58 e_v64 (by rw [he_v64]; rfl) h_v63 h_a0 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v64, s59, hinv59, h_v64⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping h_v63 he_v64 e_v64 v63
          store_step with ih.eo__24str_5fflatten s59 v64 _ hinv59 h64 (hG.rem hrem) h_v64 as ⟨v65, s60, hinv60, h_v65⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping h_v64 v64
          step as ⟨e_v66, he_v66⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s60 e_v66 (by rw [he_v66]; rfl) h_v62 h_v65 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v66, s61, hinv61, h_v66⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 dropping h_v62 h_v65 he_v66 e_v66 v62 v65
          store_step with ih.eo__24str_5fre_5fconsume_5frec s61 v55 v61 v66 _ _ _ hinv61 h64 (hG.rem hrem) h_v55 h_v61 h_v66 as ⟨v67, s62, hinv62, h_v67⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v55 h_v61 h_v66 v55 v61 v66
          store_step with ih.eo__24str_5fmembership_5fstr s62 v67 _ hinv62 h64 (hG.rem hrem) h_v67 as ⟨v68, s63, hinv63, h_v68⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v67 v67
          ite_done hinv63 hG with (eo_ite_false_rep _ hx_46 h_v68)
        · ite_branch hbv_46
          ite_stuck hinv45 hG with hx_46)
      store_step with h_ite_v69 as ⟨v69, s46, hinv46, h_v69⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_ite_v69 h_v45 hinv45 s45 v45
      step as ⟨e_v70, he_v70⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v70 (by rw [he_v70]; rfl) h_v20 h_v69 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v70, s47, hinv47, h_v70⟩ growing hG carrying h_a0 h_a1 dropping h_v20 h_v69 he_v70 hinv46 e_v70 s46 v20 v69
      store_step with Store.literal_boolean_spec s47 true hinv47 h64 as ⟨v71, s48, hinv48, h_v71⟩ growing hG carrying h_a0 h_a1 h_v70 dropping hinv47 s47
      store_step with Store.literal_boolean_spec s48 false hinv48 h64 as ⟨v72, s49, hinv49, h_v72⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping hinv48 s48
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v73, s50, hinv50, h_v73⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping hinv49 s49
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v74, s51, hinv51, h_v74⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping hinv50 s50
      step as ⟨e_v75, he_v75⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v75 (by rw [he_v75]; rfl) h_v74 h_a0 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v75, s52, hinv52, h_v75⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping h_v74 he_v75 hinv51 e_v75 s51 v74
      store_step with ih.eo__24str_5fflatten s52 v75 _ hinv52 h64 (hG.rem hrem) h_v75 as ⟨v76, s53, hinv53, h_v76⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping h_v75 hinv52 s52 v75
      step as ⟨e_v77, he_v77⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s53 e_v77 (by rw [he_v77]; rfl) h_v73 h_v76 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v77, s54, hinv54, h_v77⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v73 h_v76 he_v77 hinv53 e_v77 s53 v73 v76
      store_step with Store.literal_boolean_spec s54 true hinv54 h64 as ⟨v78, s55, hinv55, h_v78⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping hinv54 s54
      store_step with ih.eo__24re_5fflatten s55 v78 a1 _ _ hinv55 h64 (hG.rem hrem) h_v78 h_a1 as ⟨v79, s56, hinv56, h_v79⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping h_v78 hinv55 s55 v78
      store_step with CtorSpec.eo_str_2eto_5fre.constant s56 hinv56 h64 as ⟨v80, s57, hinv57, h_v80⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 dropping hinv56 s56
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s57 _ _ rfl hinv57 h64 as ⟨v81, s58, hinv58, h_v81⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 h_v80 dropping hinv57 s57
      store_step with Store.apply_rep s58 v80 v81 _ _ hinv58 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s59, hinv59, h_v82⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 dropping h_v80 h_v81 hinv58 s58 v80 v81
      store_step with ih.eo__24re_5frev_5fmap_5frev s59 v79 v82 _ _ hinv59 h64 (hG.rem hrem) h_v79 h_v82 as ⟨v83, s60, hinv60, h_v83⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping h_v79 h_v82 hinv59 s59 v79 v82
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s60 hinv60 h64 as ⟨v84, s61, hinv61, h_v84⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 dropping hinv60 s60
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s61 hinv61 h64 as ⟨v85, s62, hinv62, h_v85⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping hinv61 s61
      step as ⟨e_v86, he_v86⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s62 e_v86 (by rw [he_v86]; rfl) h_v85 h_a0 hinv62 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v86, s63, hinv63, h_v86⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping h_v85 he_v86 hinv62 e_v86 s62 v85
      store_step with ih.eo__24str_5fflatten s63 v86 _ hinv63 h64 (hG.rem hrem) h_v86 as ⟨v87, s64, hinv64, h_v87⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping h_v86 hinv63 s63 v86
      step as ⟨e_v88, he_v88⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s64 e_v88 (by rw [he_v88]; rfl) h_v84 h_v87 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v88, s65, hinv65, h_v88⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 dropping h_v84 h_v87 he_v88 hinv64 e_v88 s64 v84 v87
      store_step with ih.eo__24str_5fre_5fconsume_5frec s65 v77 v83 v88 _ _ _ hinv65 h64 (hG.rem hrem) h_v77 h_v83 h_v88 as ⟨v89, s66, hinv66, h_v89⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v77 h_v83 h_v88 hinv65 s65 v77 v83 v88
      store_step with ih.eo__24str_5fmembership_5fre s66 v89 _ hinv66 h64 (hG.rem hrem) h_v89 as ⟨v90, s67, hinv67, h_v90⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v89 hinv66 s66 v89
      store_step with CtorSpec.eo_str_2eto_5fre.constant s67 hinv67 h64 as ⟨v91, s68, hinv68, h_v91⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 dropping hinv67 s67
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s68 _ _ rfl hinv68 h64 as ⟨v92, s69, hinv69, h_v92⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 h_v91 dropping hinv68 s68
      store_step with Store.apply_rep s69 v91 v92 _ _ hinv69 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s70, hinv70, h_v93⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 dropping h_v91 h_v92 hinv69 s69 v91 v92
      step as ⟨e_v94, he_v94⟩
      store_step with Store.builtin_spec_eq s70 e_v94 (by rw [he_v94]; rfl) h_v90 h_v93 hinv70 h64 as ⟨v94, s71, hinv71, h_v94⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v90 h_v93 he_v94 hinv70 e_v94 s70 v90 v93
      step as ⟨e_v95, he_v95⟩
      store_step with Store.builtin_spec_not s71 e_v95 (by rw [he_v95]; rfl) h_v94 hinv71 h64 as ⟨v95, s72, hinv72, h_v95⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v94 he_v95 hinv71 e_v95 s71 v94
      step as ⟨e_v96, he_v96⟩
      store_step with Store.builtin_spec_and s72 e_v96 (by rw [he_v96]; rfl) h_v72 h_v95 hinv72 h64 as ⟨v96, s73, hinv73, h_v96⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v72 h_v95 he_v96 hinv72 e_v96 s72 v72 v95
      have h_ite_v121 := (show if_137_eo__24str_5fre_5fconsume s73 v96 a1 a0 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_137_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s73
        rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
        · ite_branch hbv_97
          store_step with Store.literal_boolean_spec s73 true hinv73 h64 as ⟨v97, s74, hinv74, h_v97⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v96 v96
          store_step with ih.eo__24re_5fflatten s74 v97 a1 _ _ hinv74 h64 (hG.rem hrem) h_v97 h_a1 as ⟨v98, s75, hinv75, h_v98⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v97 v97
          store_step with CtorSpec.eo_str_2eto_5fre.constant s75 hinv75 h64 as ⟨v99, s76, hinv76, h_v99⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v98 dropping
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v100, s77, hinv77, h_v100⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v98 h_v99 dropping
          store_step with Store.apply_rep s77 v99 v100 _ _ hinv77 h64 h_v99 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s78, hinv78, h_v101⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v98 dropping h_v100 h_v99 v100 v99
          store_step with ih.eo__24re_5frev_5fmap_5frev s78 v98 v101 _ _ hinv78 h64 (hG.rem hrem) h_v98 h_v101 as ⟨v102, s79, hinv79, h_v102⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v101 h_v98 v101 v98
          ite_done hinv79 hG with (eo_ite_true_rep _ hx_97 h_v102)
        · ite_branch hbv_97
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v103, s74, hinv74, h_v103⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v96 v96
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v104, s75, hinv75, h_v104⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v103 dropping
          step as ⟨e_v105, he_v105⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v105 (by rw [he_v105]; rfl) h_v104 h_a0 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v105, s76, hinv76, h_v105⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v103 dropping h_v104 he_v105 e_v105 v104
          store_step with ih.eo__24str_5fflatten s76 v105 _ hinv76 h64 (hG.rem hrem) h_v105 as ⟨v106, s77, hinv77, h_v106⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v103 dropping h_v105 v105
          step as ⟨e_v107, he_v107⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s77 e_v107 (by rw [he_v107]; rfl) h_v103 h_v106 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v107, s78, hinv78, h_v107⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v103 h_v106 he_v107 e_v107 v103 v106
          store_step with Store.literal_boolean_spec s78 true hinv78 h64 as ⟨v108, s79, hinv79, h_v108⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 dropping
          store_step with ih.eo__24re_5fflatten s79 v108 a1 _ _ hinv79 h64 (hG.rem hrem) h_v108 h_a1 as ⟨v109, s80, hinv80, h_v109⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 dropping h_v108 v108
          store_step with CtorSpec.eo_str_2eto_5fre.constant s80 hinv80 h64 as ⟨v110, s81, hinv81, h_v110⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v109 dropping hinv80 s80
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s81 _ _ rfl hinv81 h64 as ⟨v111, s82, hinv82, h_v111⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v109 h_v110 dropping hinv81 s81
          store_step with Store.apply_rep s82 v110 v111 _ _ hinv82 h64 h_v110 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s83, hinv83, h_v112⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v109 dropping h_v110 h_v111 hinv82 s82 v110 v111
          store_step with ih.eo__24re_5frev_5fmap_5frev s83 v109 v112 _ _ hinv83 h64 (hG.rem hrem) h_v109 h_v112 as ⟨v113, s84, hinv84, h_v113⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 dropping h_v109 h_v112 hinv83 s83 v109 v112
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v114, s85, hinv85, h_v114⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 dropping hinv84 s84
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v115, s86, hinv86, h_v115⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 h_v114 dropping hinv85 s85
          step as ⟨e_v116, he_v116⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v116 (by rw [he_v116]; rfl) h_v115 h_a0 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v116, s87, hinv87, h_v116⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 h_v114 dropping h_v115 he_v116 hinv86 e_v116 s86 v115
          store_step with ih.eo__24str_5fflatten s87 v116 _ hinv87 h64 (hG.rem hrem) h_v116 as ⟨v117, s88, hinv88, h_v117⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 h_v114 dropping h_v116 hinv87 s87 v116
          step as ⟨e_v118, he_v118⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v118 (by rw [he_v118]; rfl) h_v114 h_v117 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v118, s89, hinv89, h_v118⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 dropping h_v114 h_v117 he_v118 hinv88 e_v118 s88 v114 v117
          store_step with ih.eo__24str_5fre_5fconsume_5frec s89 v107 v113 v118 _ _ _ hinv89 h64 (hG.rem hrem) h_v107 h_v113 h_v118 as ⟨v119, s90, hinv90, h_v119⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v107 h_v113 h_v118 hinv89 s89 v107 v113 v118
          store_step with ih.eo__24str_5fmembership_5fre s90 v119 _ hinv90 h64 (hG.rem hrem) h_v119 as ⟨v120, s91, hinv91, h_v120⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v119 hinv90 s90 v119
          ite_done hinv91 hG with (eo_ite_false_rep _ hx_97 h_v120)
        · ite_branch hbv_97
          ite_stuck hinv73 hG with hx_97)
      store_step with h_ite_v121 as ⟨v121, s74, hinv74, h_v121⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_ite_v121 h_v96 hinv73 s73 v96
      store_step with ih.eo__24re_5fflatten s74 v71 v121 _ _ hinv74 h64 (hG.rem hrem) h_v71 h_v121 as ⟨v122, s75, hinv75, h_v122⟩ growing hG carrying h_a0 h_a1 h_v70 dropping h_v121 h_v71 hinv74 s74 v121 v71
      store_step with CtorSpec.eo_str_2eto_5fre.constant s75 hinv75 h64 as ⟨v123, s76, hinv76, h_v123⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 dropping hinv75 s75
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v124, s77, hinv77, h_v124⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 h_v123 dropping hinv76 s76
      store_step with Store.apply_rep s77 v123 v124 _ _ hinv77 h64 h_v123 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s78, hinv78, h_v125⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 dropping h_v123 h_v124 hinv77 s77 v123 v124
      store_step with ih.eo__24re_5frev_5fmap_5frev s78 v122 v125 _ _ hinv78 h64 (hG.rem hrem) h_v122 h_v125 as ⟨v126, s79, hinv79, h_v126⟩ growing hG carrying h_a0 h_a1 h_v70 dropping h_v122 h_v125 hinv78 s78 v122 v125
      tail_step with case_1_eo__24str_5fre_5fconsume_more_172 n ih s79 a0 a1 v70 v126 hinv79 h64 (hG.rem hrem) h_a0 h_a1 h_v70 h_v126 hn_a0 hn_a1 unfolding more_172_eo__24str_5fre_5fconsume as ⟨v512, s111, hinv111, h_v512⟩ growing hG
      ite_done hinv111 hG with (eo_ite_false_rep _ hx_19 h_v512)
    · ite_branch hbv_19
      ite_stuck hinv19 hG with hx_19)
  store_step with h_ite_v513 as ⟨v513, s20, hinv20, h_v513⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v513 h_v18 hinv19 s19 v18
  case_done hinv20 hG with h_v513 in EoCases.__str_re_consume.case_1 using hn_a0 hn_a1

/-- logos's `__str_re_consume` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fconsume.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_consume x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_consume.case_0 x_a0 x_a1, EoCases.__str_re_consume.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_consume
  unfold EoCases.__str_re_consume.case_0 EoCases.__str_re_consume.case_1
  logos_eq

theorem body_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fconsume.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24str_5fre_5fconsume_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fre_5fconsume_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_re_consume.case_0 EoCases.__str_re_consume.case_1

theorem eo__24str_5fre_5fconsume_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fconsume.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fconsume
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fre_5fconsume s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_consume x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fconsume_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
