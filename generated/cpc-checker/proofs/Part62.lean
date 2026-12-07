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

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v125 (n : Nat) (ih : Specs n) (s74 : Store) (v100 v2 a0 : Term) {x_v100 x_v2 x_a0 : Eo.Term}
    (hinv74 : s74.Inv) (h64 : Platform64) (hrem : s74.remaining ≤ n) (h_v100 : Represents.rep s74 v100 x_v100) (h_v2 : Represents.rep s74 v2 x_v2) (h_a0 : Represents.rep s74 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_3_eo__24str_5fre_5fconsume s74 v100 v2 a0 ⦃ r s' => s'.Inv ∧ s74.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v100 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_3_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s74
  rcases Store.boolean_value_term h_v100 with ⟨hx_101, hbv_101⟩ | ⟨hx_101, hbv_101⟩ | ⟨hx_101, hbv_101⟩
  · ite_branch hbv_101
    store_step with Store.literal_boolean_spec s74 true hinv74 h64 as ⟨v101, s75, hinv75, h_v101⟩ growing hG carrying h_a0 h_v2 dropping h_v100
    store_step with ih.eo__24re_5fflatten s75 v101 v2 _ _ hinv75 h64 (hG.rem hrem) h_v101 h_v2 as ⟨v102, s76, hinv76, h_v102⟩ growing hG carrying h_a0 h_v2 dropping h_v101 v101
    store_step with CtorSpec.eo_str_2eto_5fre.constant s76 hinv76 h64 as ⟨v103, s77, hinv77, h_v103⟩ growing hG carrying h_a0 h_v2 h_v102 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s77 _ _ rfl hinv77 h64 as ⟨v104, s78, hinv78, h_v104⟩ growing hG carrying h_a0 h_v2 h_v102 h_v103 dropping
    store_step with Store.apply_rep s78 v103 v104 _ _ hinv78 h64 h_v103 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s79, hinv79, h_v105⟩ growing hG carrying h_a0 h_v2 h_v102 dropping h_v103 h_v104 v103 v104
    store_step with ih.eo__24re_5frev_5fmap_5frev s79 v102 v105 _ _ hinv79 h64 (hG.rem hrem) h_v102 h_v105 as ⟨v106, s80, hinv80, h_v106⟩ growing hG carrying h_a0 h_v2 dropping h_v102 h_v105 v102 v105
    ite_done hinv80 hG with (eo_ite_true_rep _ hx_101 h_v106)
  · ite_branch hbv_101
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v107, s75, hinv75, h_v107⟩ growing hG carrying h_a0 h_v2 dropping h_v100
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v108, s76, hinv76, h_v108⟩ growing hG carrying h_a0 h_v2 h_v107 dropping hinv75 s75
    step as ⟨e_v109, he_v109⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v109 (by rw [he_v109]; rfl) h_v108 h_a0 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v109, s77, hinv77, h_v109⟩ growing hG carrying h_a0 h_v2 h_v107 dropping h_v108 he_v109 hinv76 e_v109 s76 v108
    store_step with ih.eo__24str_5fflatten s77 v109 _ hinv77 h64 (hG.rem hrem) h_v109 as ⟨v110, s78, hinv78, h_v110⟩ growing hG carrying h_a0 h_v2 h_v107 dropping h_v109 hinv77 s77 v109
    step as ⟨e_v111, he_v111⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s78 e_v111 (by rw [he_v111]; rfl) h_v107 h_v110 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v111, s79, hinv79, h_v111⟩ growing hG carrying h_a0 h_v2 dropping h_v107 h_v110 he_v111 hinv78 e_v111 s78 v107 v110
    store_step with Store.literal_boolean_spec s79 true hinv79 h64 as ⟨v112, s80, hinv80, h_v112⟩ growing hG carrying h_a0 h_v2 h_v111 dropping hinv79 s79
    store_step with ih.eo__24re_5fflatten s80 v112 v2 _ _ hinv80 h64 (hG.rem hrem) h_v112 h_v2 as ⟨v113, s81, hinv81, h_v113⟩ growing hG carrying h_a0 h_v111 dropping h_v112 h_v2 hinv80 s80 v112 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s81 hinv81 h64 as ⟨v114, s82, hinv82, h_v114⟩ growing hG carrying h_a0 h_v111 h_v113 dropping hinv81 s81
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s82 _ _ rfl hinv82 h64 as ⟨v115, s83, hinv83, h_v115⟩ growing hG carrying h_a0 h_v111 h_v113 h_v114 dropping hinv82 s82
    store_step with Store.apply_rep s83 v114 v115 _ _ hinv83 h64 h_v114 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s84, hinv84, h_v116⟩ growing hG carrying h_a0 h_v111 h_v113 dropping h_v114 h_v115 hinv83 s83 v114 v115
    store_step with ih.eo__24re_5frev_5fmap_5frev s84 v113 v116 _ _ hinv84 h64 (hG.rem hrem) h_v113 h_v116 as ⟨v117, s85, hinv85, h_v117⟩ growing hG carrying h_a0 h_v111 dropping h_v113 h_v116 hinv84 s84 v113 v116
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v118, s86, hinv86, h_v118⟩ growing hG carrying h_a0 h_v111 h_v117 dropping hinv85 s85
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v119, s87, hinv87, h_v119⟩ growing hG carrying h_a0 h_v111 h_v117 h_v118 dropping hinv86 s86
    step as ⟨e_v120, he_v120⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v120 (by rw [he_v120]; rfl) h_v119 h_a0 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v120, s88, hinv88, h_v120⟩ growing hG carrying h_v111 h_v117 h_v118 dropping h_a0 h_v119 he_v120 hinv87 e_v120 s87 v119
    store_step with ih.eo__24str_5fflatten s88 v120 _ hinv88 h64 (hG.rem hrem) h_v120 as ⟨v121, s89, hinv89, h_v121⟩ growing hG carrying h_v111 h_v117 h_v118 dropping h_v120 hinv88 s88 v120
    step as ⟨e_v122, he_v122⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s89 e_v122 (by rw [he_v122]; rfl) h_v118 h_v121 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v122, s90, hinv90, h_v122⟩ growing hG carrying h_v111 h_v117 dropping h_v118 h_v121 he_v122 hinv89 e_v122 s89 v118 v121
    store_step with ih.eo__24str_5fre_5fconsume_5frec s90 v111 v117 v122 _ _ _ hinv90 h64 (hG.rem hrem) h_v111 h_v117 h_v122 as ⟨v123, s91, hinv91, h_v123⟩ growing hG carrying dropping h_v111 h_v117 h_v122 hinv90 s90 v111 v117 v122
    store_step with ih.eo__24str_5fmembership_5fre s91 v123 _ hinv91 h64 (hG.rem hrem) h_v123 as ⟨v124, s92, hinv92, h_v124⟩ growing hG carrying dropping h_v123 hinv91 s91 v123
    ite_done hinv92 hG with (eo_ite_false_rep _ hx_101 h_v124)
  · ite_branch hbv_101
    ite_stuck hinv74 hG with hx_101

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v237 (n : Nat) (ih : Specs n) (s139 : Store) (v213 a0 v2 : Term) {x_v213 x_a0 x_v2 : Eo.Term}
    (hinv139 : s139.Inv) (h64 : Platform64) (hrem : s139.remaining ≤ n) (h_v213 : Represents.rep s139 v213 x_v213) (h_a0 : Represents.rep s139 a0 x_a0) (h_v2 : Represents.rep s139 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_7_eo__24str_5fre_5fconsume s139 v213 a0 v2 ⦃ r s' => s'.Inv ∧ s139.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v213 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_7_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s139
  rcases Store.boolean_value_term h_v213 with ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩
  · ite_branch hbv_214
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v214, s140, hinv140, h_v214⟩ growing hG carrying h_a0 h_v2 dropping h_v213
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v215, s141, hinv141, h_v215⟩ growing hG carrying h_a0 h_v2 h_v214 dropping
    step as ⟨e_v216, he_v216⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v216 (by rw [he_v216]; rfl) h_v215 h_a0 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v216, s142, hinv142, h_v216⟩ growing hG carrying h_a0 h_v2 h_v214 dropping h_v215 he_v216 e_v216 v215
    store_step with ih.eo__24str_5fflatten s142 v216 _ hinv142 h64 (hG.rem hrem) h_v216 as ⟨v217, s143, hinv143, h_v217⟩ growing hG carrying h_a0 h_v2 h_v214 dropping h_v216 v216
    step as ⟨e_v218, he_v218⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v218 (by rw [he_v218]; rfl) h_v214 h_v217 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v218, s144, hinv144, h_v218⟩ growing hG carrying h_a0 h_v2 dropping h_v214 h_v217 he_v218 e_v218 v214 v217
    ite_done hinv144 hG with (eo_ite_true_rep _ hx_214 h_v218)
  · ite_branch hbv_214
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v219, s140, hinv140, h_v219⟩ growing hG carrying h_a0 h_v2 dropping h_v213
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v220, s141, hinv141, h_v220⟩ growing hG carrying h_a0 h_v2 h_v219 dropping hinv140 s140
    step as ⟨e_v221, he_v221⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v221 (by rw [he_v221]; rfl) h_v220 h_a0 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v221, s142, hinv142, h_v221⟩ growing hG carrying h_a0 h_v2 h_v219 dropping h_v220 he_v221 hinv141 e_v221 s141 v220
    store_step with ih.eo__24str_5fflatten s142 v221 _ hinv142 h64 (hG.rem hrem) h_v221 as ⟨v222, s143, hinv143, h_v222⟩ growing hG carrying h_a0 h_v2 h_v219 dropping h_v221 hinv142 s142 v221
    step as ⟨e_v223, he_v223⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v223 (by rw [he_v223]; rfl) h_v219 h_v222 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v223, s144, hinv144, h_v223⟩ growing hG carrying h_a0 h_v2 dropping h_v219 h_v222 he_v223 hinv143 e_v223 s143 v219 v222
    store_step with Store.literal_boolean_spec s144 true hinv144 h64 as ⟨v224, s145, hinv145, h_v224⟩ growing hG carrying h_a0 h_v2 h_v223 dropping hinv144 s144
    store_step with ih.eo__24re_5fflatten s145 v224 v2 _ _ hinv145 h64 (hG.rem hrem) h_v224 h_v2 as ⟨v225, s146, hinv146, h_v225⟩ growing hG carrying h_a0 h_v223 dropping h_v2 h_v224 hinv145 s145 v2 v224
    store_step with CtorSpec.eo_str_2eto_5fre.constant s146 hinv146 h64 as ⟨v226, s147, hinv147, h_v226⟩ growing hG carrying h_a0 h_v223 h_v225 dropping hinv146 s146
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s147 _ _ rfl hinv147 h64 as ⟨v227, s148, hinv148, h_v227⟩ growing hG carrying h_a0 h_v223 h_v225 h_v226 dropping hinv147 s147
    store_step with Store.apply_rep s148 v226 v227 _ _ hinv148 h64 h_v226 h_v227 (by ns_tac) (by ns_tac) as ⟨v228, s149, hinv149, h_v228⟩ growing hG carrying h_a0 h_v223 h_v225 dropping h_v226 h_v227 hinv148 s148 v226 v227
    store_step with ih.eo__24re_5frev_5fmap_5frev s149 v225 v228 _ _ hinv149 h64 (hG.rem hrem) h_v225 h_v228 as ⟨v229, s150, hinv150, h_v229⟩ growing hG carrying h_a0 h_v223 dropping h_v225 h_v228 hinv149 s149 v225 v228
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s150 hinv150 h64 as ⟨v230, s151, hinv151, h_v230⟩ growing hG carrying h_a0 h_v223 h_v229 dropping hinv150 s150
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s151 hinv151 h64 as ⟨v231, s152, hinv152, h_v231⟩ growing hG carrying h_a0 h_v223 h_v229 h_v230 dropping hinv151 s151
    step as ⟨e_v232, he_v232⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s152 e_v232 (by rw [he_v232]; rfl) h_v231 h_a0 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v232, s153, hinv153, h_v232⟩ growing hG carrying h_v223 h_v229 h_v230 dropping h_a0 h_v231 he_v232 hinv152 e_v232 s152 v231
    store_step with ih.eo__24str_5fflatten s153 v232 _ hinv153 h64 (hG.rem hrem) h_v232 as ⟨v233, s154, hinv154, h_v233⟩ growing hG carrying h_v223 h_v229 h_v230 dropping h_v232 hinv153 s153 v232
    step as ⟨e_v234, he_v234⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s154 e_v234 (by rw [he_v234]; rfl) h_v230 h_v233 hinv154 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v234, s155, hinv155, h_v234⟩ growing hG carrying h_v223 h_v229 dropping h_v230 h_v233 he_v234 hinv154 e_v234 s154 v230 v233
    store_step with ih.eo__24str_5fre_5fconsume_5frec s155 v223 v229 v234 _ _ _ hinv155 h64 (hG.rem hrem) h_v223 h_v229 h_v234 as ⟨v235, s156, hinv156, h_v235⟩ growing hG carrying dropping h_v223 h_v229 h_v234 hinv155 s155 v223 v229 v234
    store_step with ih.eo__24str_5fmembership_5fstr s156 v235 _ hinv156 h64 (hG.rem hrem) h_v235 as ⟨v236, s157, hinv157, h_v236⟩ growing hG carrying dropping h_v235 hinv156 s156 v235
    ite_done hinv157 hG with (eo_ite_false_rep _ hx_214 h_v236)
  · ite_branch hbv_214
    ite_stuck hinv139 hG with hx_214

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v289 (n : Nat) (ih : Specs n) (s167 : Store) (v264 v2 a0 : Term) {x_v264 x_v2 x_a0 : Eo.Term}
    (hinv167 : s167.Inv) (h64 : Platform64) (hrem : s167.remaining ≤ n) (h_v264 : Represents.rep s167 v264 x_v264) (h_v2 : Represents.rep s167 v2 x_v2) (h_a0 : Represents.rep s167 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_9_eo__24str_5fre_5fconsume s167 v264 v2 a0 ⦃ r s' => s'.Inv ∧ s167.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v264 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_9_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s167
  rcases Store.boolean_value_term h_v264 with ⟨hx_265, hbv_265⟩ | ⟨hx_265, hbv_265⟩ | ⟨hx_265, hbv_265⟩
  · ite_branch hbv_265
    store_step with Store.literal_boolean_spec s167 true hinv167 h64 as ⟨v265, s168, hinv168, h_v265⟩ growing hG carrying h_a0 h_v2 dropping h_v264
    store_step with ih.eo__24re_5fflatten s168 v265 v2 _ _ hinv168 h64 (hG.rem hrem) h_v265 h_v2 as ⟨v266, s169, hinv169, h_v266⟩ growing hG carrying h_a0 h_v2 dropping h_v265 v265
    store_step with CtorSpec.eo_str_2eto_5fre.constant s169 hinv169 h64 as ⟨v267, s170, hinv170, h_v267⟩ growing hG carrying h_a0 h_v2 h_v266 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s170 _ _ rfl hinv170 h64 as ⟨v268, s171, hinv171, h_v268⟩ growing hG carrying h_a0 h_v2 h_v266 h_v267 dropping
    store_step with Store.apply_rep s171 v267 v268 _ _ hinv171 h64 h_v267 h_v268 (by ns_tac) (by ns_tac) as ⟨v269, s172, hinv172, h_v269⟩ growing hG carrying h_a0 h_v2 h_v266 dropping h_v267 h_v268 v267 v268
    store_step with ih.eo__24re_5frev_5fmap_5frev s172 v266 v269 _ _ hinv172 h64 (hG.rem hrem) h_v266 h_v269 as ⟨v270, s173, hinv173, h_v270⟩ growing hG carrying h_a0 h_v2 dropping h_v266 h_v269 v266 v269
    ite_done hinv173 hG with (eo_ite_true_rep _ hx_265 h_v270)
  · ite_branch hbv_265
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s167 hinv167 h64 as ⟨v271, s168, hinv168, h_v271⟩ growing hG carrying h_a0 h_v2 dropping h_v264
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s168 hinv168 h64 as ⟨v272, s169, hinv169, h_v272⟩ growing hG carrying h_a0 h_v2 h_v271 dropping hinv168 s168
    step as ⟨e_v273, he_v273⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s169 e_v273 (by rw [he_v273]; rfl) h_v272 h_a0 hinv169 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v273, s170, hinv170, h_v273⟩ growing hG carrying h_a0 h_v2 h_v271 dropping h_v272 he_v273 hinv169 e_v273 s169 v272
    store_step with ih.eo__24str_5fflatten s170 v273 _ hinv170 h64 (hG.rem hrem) h_v273 as ⟨v274, s171, hinv171, h_v274⟩ growing hG carrying h_a0 h_v2 h_v271 dropping h_v273 hinv170 s170 v273
    step as ⟨e_v275, he_v275⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s171 e_v275 (by rw [he_v275]; rfl) h_v271 h_v274 hinv171 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v275, s172, hinv172, h_v275⟩ growing hG carrying h_a0 h_v2 dropping h_v271 h_v274 he_v275 hinv171 e_v275 s171 v271 v274
    store_step with Store.literal_boolean_spec s172 true hinv172 h64 as ⟨v276, s173, hinv173, h_v276⟩ growing hG carrying h_a0 h_v2 h_v275 dropping hinv172 s172
    store_step with ih.eo__24re_5fflatten s173 v276 v2 _ _ hinv173 h64 (hG.rem hrem) h_v276 h_v2 as ⟨v277, s174, hinv174, h_v277⟩ growing hG carrying h_a0 h_v275 dropping h_v2 h_v276 hinv173 s173 v2 v276
    store_step with CtorSpec.eo_str_2eto_5fre.constant s174 hinv174 h64 as ⟨v278, s175, hinv175, h_v278⟩ growing hG carrying h_a0 h_v275 h_v277 dropping hinv174 s174
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s175 _ _ rfl hinv175 h64 as ⟨v279, s176, hinv176, h_v279⟩ growing hG carrying h_a0 h_v275 h_v277 h_v278 dropping hinv175 s175
    store_step with Store.apply_rep s176 v278 v279 _ _ hinv176 h64 h_v278 h_v279 (by ns_tac) (by ns_tac) as ⟨v280, s177, hinv177, h_v280⟩ growing hG carrying h_a0 h_v275 h_v277 dropping h_v278 h_v279 hinv176 s176 v278 v279
    store_step with ih.eo__24re_5frev_5fmap_5frev s177 v277 v280 _ _ hinv177 h64 (hG.rem hrem) h_v277 h_v280 as ⟨v281, s178, hinv178, h_v281⟩ growing hG carrying h_a0 h_v275 dropping h_v277 h_v280 hinv177 s177 v277 v280
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s178 hinv178 h64 as ⟨v282, s179, hinv179, h_v282⟩ growing hG carrying h_a0 h_v275 h_v281 dropping hinv178 s178
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s179 hinv179 h64 as ⟨v283, s180, hinv180, h_v283⟩ growing hG carrying h_a0 h_v275 h_v281 h_v282 dropping hinv179 s179
    step as ⟨e_v284, he_v284⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s180 e_v284 (by rw [he_v284]; rfl) h_v283 h_a0 hinv180 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v284, s181, hinv181, h_v284⟩ growing hG carrying h_v275 h_v281 h_v282 dropping h_a0 h_v283 he_v284 hinv180 e_v284 s180 v283
    store_step with ih.eo__24str_5fflatten s181 v284 _ hinv181 h64 (hG.rem hrem) h_v284 as ⟨v285, s182, hinv182, h_v285⟩ growing hG carrying h_v275 h_v281 h_v282 dropping h_v284 hinv181 s181 v284
    step as ⟨e_v286, he_v286⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s182 e_v286 (by rw [he_v286]; rfl) h_v282 h_v285 hinv182 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v286, s183, hinv183, h_v286⟩ growing hG carrying h_v275 h_v281 dropping h_v282 h_v285 he_v286 hinv182 e_v286 s182 v282 v285
    store_step with ih.eo__24str_5fre_5fconsume_5frec s183 v275 v281 v286 _ _ _ hinv183 h64 (hG.rem hrem) h_v275 h_v281 h_v286 as ⟨v287, s184, hinv184, h_v287⟩ growing hG carrying dropping h_v275 h_v281 h_v286 hinv183 s183 v275 v281 v286
    store_step with ih.eo__24str_5fmembership_5fre s184 v287 _ hinv184 h64 (hG.rem hrem) h_v287 as ⟨v288, s185, hinv185, h_v288⟩ growing hG carrying dropping h_v287 hinv184 s184 v287
    ite_done hinv185 hG with (eo_ite_false_rep _ hx_265 h_v288)
  · ite_branch hbv_265
    ite_stuck hinv167 hG with hx_265

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v344 (n : Nat) (ih : Specs n) (s199 : Store) (v320 a0 v2 : Term) {x_v320 x_a0 x_v2 : Eo.Term}
    (hinv199 : s199.Inv) (h64 : Platform64) (hrem : s199.remaining ≤ n) (h_v320 : Represents.rep s199 v320 x_v320) (h_a0 : Represents.rep s199 a0 x_a0) (h_v2 : Represents.rep s199 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_11_eo__24str_5fre_5fconsume s199 v320 a0 v2 ⦃ r s' => s'.Inv ∧ s199.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v320 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_11_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s199
  rcases Store.boolean_value_term h_v320 with ⟨hx_321, hbv_321⟩ | ⟨hx_321, hbv_321⟩ | ⟨hx_321, hbv_321⟩
  · ite_branch hbv_321
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s199 hinv199 h64 as ⟨v321, s200, hinv200, h_v321⟩ growing hG carrying h_a0 h_v2 dropping h_v320
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s200 hinv200 h64 as ⟨v322, s201, hinv201, h_v322⟩ growing hG carrying h_a0 h_v2 h_v321 dropping
    step as ⟨e_v323, he_v323⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s201 e_v323 (by rw [he_v323]; rfl) h_v322 h_a0 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v323, s202, hinv202, h_v323⟩ growing hG carrying h_a0 h_v2 h_v321 dropping h_v322 he_v323 e_v323 v322
    store_step with ih.eo__24str_5fflatten s202 v323 _ hinv202 h64 (hG.rem hrem) h_v323 as ⟨v324, s203, hinv203, h_v324⟩ growing hG carrying h_a0 h_v2 h_v321 dropping h_v323 v323
    step as ⟨e_v325, he_v325⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s203 e_v325 (by rw [he_v325]; rfl) h_v321 h_v324 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v325, s204, hinv204, h_v325⟩ growing hG carrying h_a0 h_v2 dropping h_v321 h_v324 he_v325 e_v325 v321 v324
    ite_done hinv204 hG with (eo_ite_true_rep _ hx_321 h_v325)
  · ite_branch hbv_321
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s199 hinv199 h64 as ⟨v326, s200, hinv200, h_v326⟩ growing hG carrying h_a0 h_v2 dropping h_v320
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s200 hinv200 h64 as ⟨v327, s201, hinv201, h_v327⟩ growing hG carrying h_a0 h_v2 h_v326 dropping hinv200 s200
    step as ⟨e_v328, he_v328⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s201 e_v328 (by rw [he_v328]; rfl) h_v327 h_a0 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v328, s202, hinv202, h_v328⟩ growing hG carrying h_a0 h_v2 h_v326 dropping h_v327 he_v328 hinv201 e_v328 s201 v327
    store_step with ih.eo__24str_5fflatten s202 v328 _ hinv202 h64 (hG.rem hrem) h_v328 as ⟨v329, s203, hinv203, h_v329⟩ growing hG carrying h_a0 h_v2 h_v326 dropping h_v328 hinv202 s202 v328
    step as ⟨e_v330, he_v330⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s203 e_v330 (by rw [he_v330]; rfl) h_v326 h_v329 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v330, s204, hinv204, h_v330⟩ growing hG carrying h_a0 h_v2 dropping h_v326 h_v329 he_v330 hinv203 e_v330 s203 v326 v329
    store_step with Store.literal_boolean_spec s204 true hinv204 h64 as ⟨v331, s205, hinv205, h_v331⟩ growing hG carrying h_a0 h_v2 h_v330 dropping hinv204 s204
    store_step with ih.eo__24re_5fflatten s205 v331 v2 _ _ hinv205 h64 (hG.rem hrem) h_v331 h_v2 as ⟨v332, s206, hinv206, h_v332⟩ growing hG carrying h_a0 h_v330 dropping h_v2 h_v331 hinv205 s205 v2 v331
    store_step with CtorSpec.eo_str_2eto_5fre.constant s206 hinv206 h64 as ⟨v333, s207, hinv207, h_v333⟩ growing hG carrying h_a0 h_v330 h_v332 dropping hinv206 s206
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s207 _ _ rfl hinv207 h64 as ⟨v334, s208, hinv208, h_v334⟩ growing hG carrying h_a0 h_v330 h_v332 h_v333 dropping hinv207 s207
    store_step with Store.apply_rep s208 v333 v334 _ _ hinv208 h64 h_v333 h_v334 (by ns_tac) (by ns_tac) as ⟨v335, s209, hinv209, h_v335⟩ growing hG carrying h_a0 h_v330 h_v332 dropping h_v333 h_v334 hinv208 s208 v333 v334
    store_step with ih.eo__24re_5frev_5fmap_5frev s209 v332 v335 _ _ hinv209 h64 (hG.rem hrem) h_v332 h_v335 as ⟨v336, s210, hinv210, h_v336⟩ growing hG carrying h_a0 h_v330 dropping h_v332 h_v335 hinv209 s209 v332 v335
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s210 hinv210 h64 as ⟨v337, s211, hinv211, h_v337⟩ growing hG carrying h_a0 h_v330 h_v336 dropping hinv210 s210
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s211 hinv211 h64 as ⟨v338, s212, hinv212, h_v338⟩ growing hG carrying h_a0 h_v330 h_v336 h_v337 dropping hinv211 s211
    step as ⟨e_v339, he_v339⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s212 e_v339 (by rw [he_v339]; rfl) h_v338 h_a0 hinv212 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v339, s213, hinv213, h_v339⟩ growing hG carrying h_v330 h_v336 h_v337 dropping h_a0 h_v338 he_v339 hinv212 e_v339 s212 v338
    store_step with ih.eo__24str_5fflatten s213 v339 _ hinv213 h64 (hG.rem hrem) h_v339 as ⟨v340, s214, hinv214, h_v340⟩ growing hG carrying h_v330 h_v336 h_v337 dropping h_v339 hinv213 s213 v339
    step as ⟨e_v341, he_v341⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s214 e_v341 (by rw [he_v341]; rfl) h_v337 h_v340 hinv214 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v341, s215, hinv215, h_v341⟩ growing hG carrying h_v330 h_v336 dropping h_v337 h_v340 he_v341 hinv214 e_v341 s214 v337 v340
    store_step with ih.eo__24str_5fre_5fconsume_5frec s215 v330 v336 v341 _ _ _ hinv215 h64 (hG.rem hrem) h_v330 h_v336 h_v341 as ⟨v342, s216, hinv216, h_v342⟩ growing hG carrying dropping h_v330 h_v336 h_v341 hinv215 s215 v330 v336 v341
    store_step with ih.eo__24str_5fmembership_5fstr s216 v342 _ hinv216 h64 (hG.rem hrem) h_v342 as ⟨v343, s217, hinv217, h_v343⟩ growing hG carrying dropping h_v342 hinv216 s216 v342
    ite_done hinv217 hG with (eo_ite_false_rep _ hx_321 h_v343)
  · ite_branch hbv_321
    ite_stuck hinv199 hG with hx_321

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v402 (n : Nat) (ih : Specs n) (s234 : Store) (v378 a0 v2 : Term) {x_v378 x_a0 x_v2 : Eo.Term}
    (hinv234 : s234.Inv) (h64 : Platform64) (hrem : s234.remaining ≤ n) (h_v378 : Represents.rep s234 v378 x_v378) (h_a0 : Represents.rep s234 a0 x_a0) (h_v2 : Represents.rep s234 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_13_eo__24str_5fre_5fconsume s234 v378 a0 v2 ⦃ r s' => s'.Inv ∧ s234.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v378 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_13_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s234
  rcases Store.boolean_value_term h_v378 with ⟨hx_379, hbv_379⟩ | ⟨hx_379, hbv_379⟩ | ⟨hx_379, hbv_379⟩
  · ite_branch hbv_379
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s234 hinv234 h64 as ⟨v379, s235, hinv235, h_v379⟩ growing hG carrying h_a0 h_v2 dropping h_v378
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s235 hinv235 h64 as ⟨v380, s236, hinv236, h_v380⟩ growing hG carrying h_a0 h_v2 h_v379 dropping
    step as ⟨e_v381, he_v381⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s236 e_v381 (by rw [he_v381]; rfl) h_v380 h_a0 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v381, s237, hinv237, h_v381⟩ growing hG carrying h_a0 h_v2 h_v379 dropping h_v380 he_v381 e_v381 v380
    store_step with ih.eo__24str_5fflatten s237 v381 _ hinv237 h64 (hG.rem hrem) h_v381 as ⟨v382, s238, hinv238, h_v382⟩ growing hG carrying h_a0 h_v2 h_v379 dropping h_v381 v381
    step as ⟨e_v383, he_v383⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s238 e_v383 (by rw [he_v383]; rfl) h_v379 h_v382 hinv238 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v383, s239, hinv239, h_v383⟩ growing hG carrying h_a0 h_v2 dropping h_v379 h_v382 he_v383 e_v383 v379 v382
    ite_done hinv239 hG with (eo_ite_true_rep _ hx_379 h_v383)
  · ite_branch hbv_379
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s234 hinv234 h64 as ⟨v384, s235, hinv235, h_v384⟩ growing hG carrying h_a0 h_v2 dropping h_v378
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s235 hinv235 h64 as ⟨v385, s236, hinv236, h_v385⟩ growing hG carrying h_a0 h_v2 h_v384 dropping hinv235 s235
    step as ⟨e_v386, he_v386⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s236 e_v386 (by rw [he_v386]; rfl) h_v385 h_a0 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v386, s237, hinv237, h_v386⟩ growing hG carrying h_a0 h_v2 h_v384 dropping h_v385 he_v386 hinv236 e_v386 s236 v385
    store_step with ih.eo__24str_5fflatten s237 v386 _ hinv237 h64 (hG.rem hrem) h_v386 as ⟨v387, s238, hinv238, h_v387⟩ growing hG carrying h_a0 h_v2 h_v384 dropping h_v386 hinv237 s237 v386
    step as ⟨e_v388, he_v388⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s238 e_v388 (by rw [he_v388]; rfl) h_v384 h_v387 hinv238 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v388, s239, hinv239, h_v388⟩ growing hG carrying h_a0 h_v2 dropping h_v384 h_v387 he_v388 hinv238 e_v388 s238 v384 v387
    store_step with Store.literal_boolean_spec s239 true hinv239 h64 as ⟨v389, s240, hinv240, h_v389⟩ growing hG carrying h_a0 h_v2 h_v388 dropping hinv239 s239
    store_step with ih.eo__24re_5fflatten s240 v389 v2 _ _ hinv240 h64 (hG.rem hrem) h_v389 h_v2 as ⟨v390, s241, hinv241, h_v390⟩ growing hG carrying h_a0 h_v388 dropping h_v2 h_v389 hinv240 s240 v2 v389
    store_step with CtorSpec.eo_str_2eto_5fre.constant s241 hinv241 h64 as ⟨v391, s242, hinv242, h_v391⟩ growing hG carrying h_a0 h_v388 h_v390 dropping hinv241 s241
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s242 _ _ rfl hinv242 h64 as ⟨v392, s243, hinv243, h_v392⟩ growing hG carrying h_a0 h_v388 h_v390 h_v391 dropping hinv242 s242
    store_step with Store.apply_rep s243 v391 v392 _ _ hinv243 h64 h_v391 h_v392 (by ns_tac) (by ns_tac) as ⟨v393, s244, hinv244, h_v393⟩ growing hG carrying h_a0 h_v388 h_v390 dropping h_v391 h_v392 hinv243 s243 v391 v392
    store_step with ih.eo__24re_5frev_5fmap_5frev s244 v390 v393 _ _ hinv244 h64 (hG.rem hrem) h_v390 h_v393 as ⟨v394, s245, hinv245, h_v394⟩ growing hG carrying h_a0 h_v388 dropping h_v390 h_v393 hinv244 s244 v390 v393
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s245 hinv245 h64 as ⟨v395, s246, hinv246, h_v395⟩ growing hG carrying h_a0 h_v388 h_v394 dropping hinv245 s245
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s246 hinv246 h64 as ⟨v396, s247, hinv247, h_v396⟩ growing hG carrying h_a0 h_v388 h_v394 h_v395 dropping hinv246 s246
    step as ⟨e_v397, he_v397⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s247 e_v397 (by rw [he_v397]; rfl) h_v396 h_a0 hinv247 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v397, s248, hinv248, h_v397⟩ growing hG carrying h_v388 h_v394 h_v395 dropping h_a0 h_v396 he_v397 hinv247 e_v397 s247 v396
    store_step with ih.eo__24str_5fflatten s248 v397 _ hinv248 h64 (hG.rem hrem) h_v397 as ⟨v398, s249, hinv249, h_v398⟩ growing hG carrying h_v388 h_v394 h_v395 dropping h_v397 hinv248 s248 v397
    step as ⟨e_v399, he_v399⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s249 e_v399 (by rw [he_v399]; rfl) h_v395 h_v398 hinv249 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v399, s250, hinv250, h_v399⟩ growing hG carrying h_v388 h_v394 dropping h_v395 h_v398 he_v399 hinv249 e_v399 s249 v395 v398
    store_step with ih.eo__24str_5fre_5fconsume_5frec s250 v388 v394 v399 _ _ _ hinv250 h64 (hG.rem hrem) h_v388 h_v394 h_v399 as ⟨v400, s251, hinv251, h_v400⟩ growing hG carrying dropping h_v388 h_v394 h_v399 hinv250 s250 v388 v394 v399
    store_step with ih.eo__24str_5fmembership_5fstr s251 v400 _ hinv251 h64 (hG.rem hrem) h_v400 as ⟨v401, s252, hinv252, h_v401⟩ growing hG carrying dropping h_v400 hinv251 s251 v400
    ite_done hinv252 hG with (eo_ite_false_rep _ hx_379 h_v401)
  · ite_branch hbv_379
    ite_stuck hinv234 hG with hx_379

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v454 (n : Nat) (ih : Specs n) (s262 : Store) (v429 v2 a0 : Term) {x_v429 x_v2 x_a0 : Eo.Term}
    (hinv262 : s262.Inv) (h64 : Platform64) (hrem : s262.remaining ≤ n) (h_v429 : Represents.rep s262 v429 x_v429) (h_v2 : Represents.rep s262 v2 x_v2) (h_a0 : Represents.rep s262 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_15_eo__24str_5fre_5fconsume s262 v429 v2 a0 ⦃ r s' => s'.Inv ∧ s262.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v429 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_15_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s262
  rcases Store.boolean_value_term h_v429 with ⟨hx_430, hbv_430⟩ | ⟨hx_430, hbv_430⟩ | ⟨hx_430, hbv_430⟩
  · ite_branch hbv_430
    store_step with Store.literal_boolean_spec s262 true hinv262 h64 as ⟨v430, s263, hinv263, h_v430⟩ growing hG carrying h_a0 h_v2 dropping h_v429
    store_step with ih.eo__24re_5fflatten s263 v430 v2 _ _ hinv263 h64 (hG.rem hrem) h_v430 h_v2 as ⟨v431, s264, hinv264, h_v431⟩ growing hG carrying h_a0 h_v2 dropping h_v430 v430
    store_step with CtorSpec.eo_str_2eto_5fre.constant s264 hinv264 h64 as ⟨v432, s265, hinv265, h_v432⟩ growing hG carrying h_a0 h_v2 h_v431 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s265 _ _ rfl hinv265 h64 as ⟨v433, s266, hinv266, h_v433⟩ growing hG carrying h_a0 h_v2 h_v431 h_v432 dropping
    store_step with Store.apply_rep s266 v432 v433 _ _ hinv266 h64 h_v432 h_v433 (by ns_tac) (by ns_tac) as ⟨v434, s267, hinv267, h_v434⟩ growing hG carrying h_a0 h_v2 h_v431 dropping h_v432 h_v433 v432 v433
    store_step with ih.eo__24re_5frev_5fmap_5frev s267 v431 v434 _ _ hinv267 h64 (hG.rem hrem) h_v431 h_v434 as ⟨v435, s268, hinv268, h_v435⟩ growing hG carrying h_a0 h_v2 dropping h_v431 h_v434 v431 v434
    ite_done hinv268 hG with (eo_ite_true_rep _ hx_430 h_v435)
  · ite_branch hbv_430
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s262 hinv262 h64 as ⟨v436, s263, hinv263, h_v436⟩ growing hG carrying h_a0 h_v2 dropping h_v429
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s263 hinv263 h64 as ⟨v437, s264, hinv264, h_v437⟩ growing hG carrying h_a0 h_v2 h_v436 dropping hinv263 s263
    step as ⟨e_v438, he_v438⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s264 e_v438 (by rw [he_v438]; rfl) h_v437 h_a0 hinv264 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v438, s265, hinv265, h_v438⟩ growing hG carrying h_a0 h_v2 h_v436 dropping h_v437 he_v438 hinv264 e_v438 s264 v437
    store_step with ih.eo__24str_5fflatten s265 v438 _ hinv265 h64 (hG.rem hrem) h_v438 as ⟨v439, s266, hinv266, h_v439⟩ growing hG carrying h_a0 h_v2 h_v436 dropping h_v438 hinv265 s265 v438
    step as ⟨e_v440, he_v440⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s266 e_v440 (by rw [he_v440]; rfl) h_v436 h_v439 hinv266 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v440, s267, hinv267, h_v440⟩ growing hG carrying h_a0 h_v2 dropping h_v436 h_v439 he_v440 hinv266 e_v440 s266 v436 v439
    store_step with Store.literal_boolean_spec s267 true hinv267 h64 as ⟨v441, s268, hinv268, h_v441⟩ growing hG carrying h_a0 h_v2 h_v440 dropping hinv267 s267
    store_step with ih.eo__24re_5fflatten s268 v441 v2 _ _ hinv268 h64 (hG.rem hrem) h_v441 h_v2 as ⟨v442, s269, hinv269, h_v442⟩ growing hG carrying h_a0 h_v440 dropping h_v2 h_v441 hinv268 s268 v2 v441
    store_step with CtorSpec.eo_str_2eto_5fre.constant s269 hinv269 h64 as ⟨v443, s270, hinv270, h_v443⟩ growing hG carrying h_a0 h_v440 h_v442 dropping hinv269 s269
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s270 _ _ rfl hinv270 h64 as ⟨v444, s271, hinv271, h_v444⟩ growing hG carrying h_a0 h_v440 h_v442 h_v443 dropping hinv270 s270
    store_step with Store.apply_rep s271 v443 v444 _ _ hinv271 h64 h_v443 h_v444 (by ns_tac) (by ns_tac) as ⟨v445, s272, hinv272, h_v445⟩ growing hG carrying h_a0 h_v440 h_v442 dropping h_v443 h_v444 hinv271 s271 v443 v444
    store_step with ih.eo__24re_5frev_5fmap_5frev s272 v442 v445 _ _ hinv272 h64 (hG.rem hrem) h_v442 h_v445 as ⟨v446, s273, hinv273, h_v446⟩ growing hG carrying h_a0 h_v440 dropping h_v442 h_v445 hinv272 s272 v442 v445
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s273 hinv273 h64 as ⟨v447, s274, hinv274, h_v447⟩ growing hG carrying h_a0 h_v440 h_v446 dropping hinv273 s273
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s274 hinv274 h64 as ⟨v448, s275, hinv275, h_v448⟩ growing hG carrying h_a0 h_v440 h_v446 h_v447 dropping hinv274 s274
    step as ⟨e_v449, he_v449⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s275 e_v449 (by rw [he_v449]; rfl) h_v448 h_a0 hinv275 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v449, s276, hinv276, h_v449⟩ growing hG carrying h_v440 h_v446 h_v447 dropping h_a0 h_v448 he_v449 hinv275 e_v449 s275 v448
    store_step with ih.eo__24str_5fflatten s276 v449 _ hinv276 h64 (hG.rem hrem) h_v449 as ⟨v450, s277, hinv277, h_v450⟩ growing hG carrying h_v440 h_v446 h_v447 dropping h_v449 hinv276 s276 v449
    step as ⟨e_v451, he_v451⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s277 e_v451 (by rw [he_v451]; rfl) h_v447 h_v450 hinv277 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v451, s278, hinv278, h_v451⟩ growing hG carrying h_v440 h_v446 dropping h_v447 h_v450 he_v451 hinv277 e_v451 s277 v447 v450
    store_step with ih.eo__24str_5fre_5fconsume_5frec s278 v440 v446 v451 _ _ _ hinv278 h64 (hG.rem hrem) h_v440 h_v446 h_v451 as ⟨v452, s279, hinv279, h_v452⟩ growing hG carrying dropping h_v440 h_v446 h_v451 hinv278 s278 v440 v446 v451
    store_step with ih.eo__24str_5fmembership_5fre s279 v452 _ hinv279 h64 (hG.rem hrem) h_v452 as ⟨v453, s280, hinv280, h_v453⟩ growing hG carrying dropping h_v452 hinv279 s279 v452
    ite_done hinv280 hG with (eo_ite_false_rep _ hx_430 h_v453)
  · ite_branch hbv_430
    ite_stuck hinv262 hG with hx_430

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v509 (n : Nat) (ih : Specs n) (s294 : Store) (v485 a0 v2 : Term) {x_v485 x_a0 x_v2 : Eo.Term}
    (hinv294 : s294.Inv) (h64 : Platform64) (hrem : s294.remaining ≤ n) (h_v485 : Represents.rep s294 v485 x_v485) (h_a0 : Represents.rep s294 a0 x_a0) (h_v2 : Represents.rep s294 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_17_eo__24str_5fre_5fconsume s294 v485 a0 v2 ⦃ r s' => s'.Inv ∧ s294.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v485 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_17_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s294
  rcases Store.boolean_value_term h_v485 with ⟨hx_486, hbv_486⟩ | ⟨hx_486, hbv_486⟩ | ⟨hx_486, hbv_486⟩
  · ite_branch hbv_486
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s294 hinv294 h64 as ⟨v486, s295, hinv295, h_v486⟩ growing hG carrying h_a0 h_v2 dropping h_v485
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s295 hinv295 h64 as ⟨v487, s296, hinv296, h_v487⟩ growing hG carrying h_a0 h_v2 h_v486 dropping
    step as ⟨e_v488, he_v488⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s296 e_v488 (by rw [he_v488]; rfl) h_v487 h_a0 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v488, s297, hinv297, h_v488⟩ growing hG carrying h_a0 h_v2 h_v486 dropping h_v487 he_v488 e_v488 v487
    store_step with ih.eo__24str_5fflatten s297 v488 _ hinv297 h64 (hG.rem hrem) h_v488 as ⟨v489, s298, hinv298, h_v489⟩ growing hG carrying h_a0 h_v2 h_v486 dropping h_v488 v488
    step as ⟨e_v490, he_v490⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s298 e_v490 (by rw [he_v490]; rfl) h_v486 h_v489 hinv298 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v490, s299, hinv299, h_v490⟩ growing hG carrying h_a0 h_v2 dropping h_v486 h_v489 he_v490 e_v490 v486 v489
    ite_done hinv299 hG with (eo_ite_true_rep _ hx_486 h_v490)
  · ite_branch hbv_486
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s294 hinv294 h64 as ⟨v491, s295, hinv295, h_v491⟩ growing hG carrying h_a0 h_v2 dropping h_v485
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s295 hinv295 h64 as ⟨v492, s296, hinv296, h_v492⟩ growing hG carrying h_a0 h_v2 h_v491 dropping hinv295 s295
    step as ⟨e_v493, he_v493⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s296 e_v493 (by rw [he_v493]; rfl) h_v492 h_a0 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v493, s297, hinv297, h_v493⟩ growing hG carrying h_a0 h_v2 h_v491 dropping h_v492 he_v493 hinv296 e_v493 s296 v492
    store_step with ih.eo__24str_5fflatten s297 v493 _ hinv297 h64 (hG.rem hrem) h_v493 as ⟨v494, s298, hinv298, h_v494⟩ growing hG carrying h_a0 h_v2 h_v491 dropping h_v493 hinv297 s297 v493
    step as ⟨e_v495, he_v495⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s298 e_v495 (by rw [he_v495]; rfl) h_v491 h_v494 hinv298 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v495, s299, hinv299, h_v495⟩ growing hG carrying h_a0 h_v2 dropping h_v491 h_v494 he_v495 hinv298 e_v495 s298 v491 v494
    store_step with Store.literal_boolean_spec s299 true hinv299 h64 as ⟨v496, s300, hinv300, h_v496⟩ growing hG carrying h_a0 h_v2 h_v495 dropping hinv299 s299
    store_step with ih.eo__24re_5fflatten s300 v496 v2 _ _ hinv300 h64 (hG.rem hrem) h_v496 h_v2 as ⟨v497, s301, hinv301, h_v497⟩ growing hG carrying h_a0 h_v495 dropping h_v2 h_v496 hinv300 s300 v2 v496
    store_step with CtorSpec.eo_str_2eto_5fre.constant s301 hinv301 h64 as ⟨v498, s302, hinv302, h_v498⟩ growing hG carrying h_a0 h_v495 h_v497 dropping hinv301 s301
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s302 _ _ rfl hinv302 h64 as ⟨v499, s303, hinv303, h_v499⟩ growing hG carrying h_a0 h_v495 h_v497 h_v498 dropping hinv302 s302
    store_step with Store.apply_rep s303 v498 v499 _ _ hinv303 h64 h_v498 h_v499 (by ns_tac) (by ns_tac) as ⟨v500, s304, hinv304, h_v500⟩ growing hG carrying h_a0 h_v495 h_v497 dropping h_v498 h_v499 hinv303 s303 v498 v499
    store_step with ih.eo__24re_5frev_5fmap_5frev s304 v497 v500 _ _ hinv304 h64 (hG.rem hrem) h_v497 h_v500 as ⟨v501, s305, hinv305, h_v501⟩ growing hG carrying h_a0 h_v495 dropping h_v497 h_v500 hinv304 s304 v497 v500
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s305 hinv305 h64 as ⟨v502, s306, hinv306, h_v502⟩ growing hG carrying h_a0 h_v495 h_v501 dropping hinv305 s305
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s306 hinv306 h64 as ⟨v503, s307, hinv307, h_v503⟩ growing hG carrying h_a0 h_v495 h_v501 h_v502 dropping hinv306 s306
    step as ⟨e_v504, he_v504⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s307 e_v504 (by rw [he_v504]; rfl) h_v503 h_a0 hinv307 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v504, s308, hinv308, h_v504⟩ growing hG carrying h_v495 h_v501 h_v502 dropping h_a0 h_v503 he_v504 hinv307 e_v504 s307 v503
    store_step with ih.eo__24str_5fflatten s308 v504 _ hinv308 h64 (hG.rem hrem) h_v504 as ⟨v505, s309, hinv309, h_v505⟩ growing hG carrying h_v495 h_v501 h_v502 dropping h_v504 hinv308 s308 v504
    step as ⟨e_v506, he_v506⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s309 e_v506 (by rw [he_v506]; rfl) h_v502 h_v505 hinv309 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v506, s310, hinv310, h_v506⟩ growing hG carrying h_v495 h_v501 dropping h_v502 h_v505 he_v506 hinv309 e_v506 s309 v502 v505
    store_step with ih.eo__24str_5fre_5fconsume_5frec s310 v495 v501 v506 _ _ _ hinv310 h64 (hG.rem hrem) h_v495 h_v501 h_v506 as ⟨v507, s311, hinv311, h_v507⟩ growing hG carrying dropping h_v495 h_v501 h_v506 hinv310 s310 v495 v501 v506
    store_step with ih.eo__24str_5fmembership_5fstr s311 v507 _ hinv311 h64 (hG.rem hrem) h_v507 as ⟨v508, s312, hinv312, h_v508⟩ growing hG carrying dropping h_v507 hinv311 s311 v507
    ite_done hinv312 hG with (eo_ite_false_rep _ hx_486 h_v508)
  · ite_branch hbv_486
    ite_stuck hinv294 hG with hx_486

set_option maxHeartbeats 5730000 in
/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v516 (n : Nat) (ih : Specs n) (s111 : Store) (v184 a0 v2 : Term) {x_v184 x_a0 x_v2 : Eo.Term}
    (hinv111 : s111.Inv) (h64 : Platform64) (hrem : s111.remaining ≤ n) (h_v184 : Represents.rep s111 v184 x_v184) (h_a0 : Represents.rep s111 a0 x_a0) (h_v2 : Represents.rep s111 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_33_eo__24str_5fre_5fconsume s111 v184 a0 v2 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v184 (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_33_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s111
  rcases Store.boolean_value_term h_v184 with ⟨hx_185, hbv_185⟩ | ⟨hx_185, hbv_185⟩ | ⟨hx_185, hbv_185⟩
  · ite_branch hbv_185
    store_step with Store.literal_boolean_spec s111 false hinv111 h64 as ⟨v185, s112, hinv112, h_v185⟩ growing hG carrying h_a0 h_v2 dropping h_v184
    ite_done hinv112 hG with (eo_ite_true_rep _ hx_185 h_v185)
  · ite_branch hbv_185
    store_step with CtorSpec.eo_str_2ein_5fre.constant s111 hinv111 h64 as ⟨v186, s112, hinv112, h_v186⟩ growing hG carrying h_a0 h_v2 dropping h_v184
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v187, s113, hinv113, h_v187⟩ growing hG carrying h_a0 h_v2 h_v186 dropping hinv112 s112
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v188, s114, hinv114, h_v188⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping hinv113 s113
    store_step with Store.literal_boolean_spec s114 true hinv114 h64 as ⟨v189, s115, hinv115, h_v189⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping hinv114 s114
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s115 hinv115 h64 as ⟨v190, s116, hinv116, h_v190⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping hinv115 s115
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v191, s117, hinv117, h_v191⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v190 dropping hinv116 s116
    step as ⟨e_v192, he_v192⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v192 (by rw [he_v192]; rfl) h_v191 h_a0 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v192, s118, hinv118, h_v192⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v190 dropping h_v191 he_v192 hinv117 e_v192 s117 v191
    store_step with ih.eo__24str_5fflatten s118 v192 _ hinv118 h64 (hG.rem hrem) h_v192 as ⟨v193, s119, hinv119, h_v193⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v190 dropping h_v192 hinv118 s118 v192
    step as ⟨e_v194, he_v194⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v194 (by rw [he_v194]; rfl) h_v190 h_v193 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v194, s120, hinv120, h_v194⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v190 h_v193 he_v194 hinv119 e_v194 s119 v190 v193
    store_step with Store.literal_boolean_spec s120 true hinv120 h64 as ⟨v195, s121, hinv121, h_v195⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 dropping hinv120 s120
    store_step with ih.eo__24re_5fflatten s121 v195 v2 _ _ hinv121 h64 (hG.rem hrem) h_v195 h_v2 as ⟨v196, s122, hinv122, h_v196⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 dropping h_v195 hinv121 s121 v195
    store_step with CtorSpec.eo_str_2eto_5fre.constant s122 hinv122 h64 as ⟨v197, s123, hinv123, h_v197⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v196 dropping hinv122 s122
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s123 _ _ rfl hinv123 h64 as ⟨v198, s124, hinv124, h_v198⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v196 h_v197 dropping hinv123 s123
    store_step with Store.apply_rep s124 v197 v198 _ _ hinv124 h64 h_v197 h_v198 (by ns_tac) (by ns_tac) as ⟨v199, s125, hinv125, h_v199⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v196 dropping h_v197 h_v198 hinv124 s124 v197 v198
    store_step with ih.eo__24re_5frev_5fmap_5frev s125 v196 v199 _ _ hinv125 h64 (hG.rem hrem) h_v196 h_v199 as ⟨v200, s126, hinv126, h_v200⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 dropping h_v196 h_v199 hinv125 s125 v196 v199
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s126 hinv126 h64 as ⟨v201, s127, hinv127, h_v201⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 dropping hinv126 s126
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s127 hinv127 h64 as ⟨v202, s128, hinv128, h_v202⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 h_v201 dropping hinv127 s127
    step as ⟨e_v203, he_v203⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s128 e_v203 (by rw [he_v203]; rfl) h_v202 h_a0 hinv128 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v203, s129, hinv129, h_v203⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 h_v201 dropping h_v202 he_v203 hinv128 e_v203 s128 v202
    store_step with ih.eo__24str_5fflatten s129 v203 _ hinv129 h64 (hG.rem hrem) h_v203 as ⟨v204, s130, hinv130, h_v204⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 h_v201 dropping h_v203 hinv129 s129 v203
    step as ⟨e_v205, he_v205⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s130 e_v205 (by rw [he_v205]; rfl) h_v201 h_v204 hinv130 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v205, s131, hinv131, h_v205⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 dropping h_v201 h_v204 he_v205 hinv130 e_v205 s130 v201 v204
    store_step with ih.eo__24str_5fre_5fconsume_5frec s131 v194 v200 v205 _ _ _ hinv131 h64 (hG.rem hrem) h_v194 h_v200 h_v205 as ⟨v206, s132, hinv132, h_v206⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v194 h_v200 h_v205 hinv131 s131 v194 v200 v205
    store_step with ih.eo__24str_5fmembership_5fre s132 v206 _ hinv132 h64 (hG.rem hrem) h_v206 as ⟨v207, s133, hinv133, h_v207⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v206 hinv132 s132 v206
    store_step with CtorSpec.eo_str_2eto_5fre.constant s133 hinv133 h64 as ⟨v208, s134, hinv134, h_v208⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v207 dropping hinv133 s133
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s134 _ _ rfl hinv134 h64 as ⟨v209, s135, hinv135, h_v209⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v207 h_v208 dropping hinv134 s134
    store_step with Store.apply_rep s135 v208 v209 _ _ hinv135 h64 h_v208 h_v209 (by ns_tac) (by ns_tac) as ⟨v210, s136, hinv136, h_v210⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v207 dropping h_v208 h_v209 hinv135 s135 v208 v209
    step as ⟨e_v211, he_v211⟩
    store_step with Store.builtin_spec_eq s136 e_v211 (by rw [he_v211]; rfl) h_v207 h_v210 hinv136 h64 as ⟨v211, s137, hinv137, h_v211⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v207 h_v210 he_v211 hinv136 e_v211 s136 v207 v210
    step as ⟨e_v212, he_v212⟩
    store_step with Store.builtin_spec_not s137 e_v212 (by rw [he_v212]; rfl) h_v211 hinv137 h64 as ⟨v212, s138, hinv138, h_v212⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v211 he_v212 hinv137 e_v212 s137 v211
    step as ⟨e_v213, he_v213⟩
    store_step with Store.builtin_spec_and s138 e_v213 (by rw [he_v213]; rfl) h_v189 h_v212 hinv138 h64 as ⟨v213, s139, hinv139, h_v213⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v189 h_v212 he_v213 hinv138 e_v213 s138 v189 v212
    have h_ite_v237 := case_0_eo__24str_5fre_5fconsume_ite_v237 n ih s139 v213 a0 v2 hinv139 h64 (hG.rem hrem) h_v213 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v237 as ⟨v237, s140, hinv140, h_v237⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_ite_v237 h_v213 hinv139 s139 v213
    step as ⟨e_v238, he_v238⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s140 e_v238 (by rw [he_v238]; rfl) h_v188 h_v237 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v238, s141, hinv141, h_v238⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v188 h_v237 he_v238 hinv140 e_v238 s140 v188 v237
    store_step with Store.literal_boolean_spec s141 true hinv141 h64 as ⟨v239, s142, hinv142, h_v239⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 dropping hinv141 s141
    store_step with Store.literal_boolean_spec s142 true hinv142 h64 as ⟨v240, s143, hinv143, h_v240⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping hinv142 s142
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s143 hinv143 h64 as ⟨v241, s144, hinv144, h_v241⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping hinv143 s143
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s144 hinv144 h64 as ⟨v242, s145, hinv145, h_v242⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v241 dropping hinv144 s144
    step as ⟨e_v243, he_v243⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s145 e_v243 (by rw [he_v243]; rfl) h_v242 h_a0 hinv145 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v243, s146, hinv146, h_v243⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v241 dropping h_v242 he_v243 hinv145 e_v243 s145 v242
    store_step with ih.eo__24str_5fflatten s146 v243 _ hinv146 h64 (hG.rem hrem) h_v243 as ⟨v244, s147, hinv147, h_v244⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v241 dropping h_v243 hinv146 s146 v243
    step as ⟨e_v245, he_v245⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s147 e_v245 (by rw [he_v245]; rfl) h_v241 h_v244 hinv147 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v245, s148, hinv148, h_v245⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v241 h_v244 he_v245 hinv147 e_v245 s147 v241 v244
    store_step with Store.literal_boolean_spec s148 true hinv148 h64 as ⟨v246, s149, hinv149, h_v246⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 dropping hinv148 s148
    store_step with ih.eo__24re_5fflatten s149 v246 v2 _ _ hinv149 h64 (hG.rem hrem) h_v246 h_v2 as ⟨v247, s150, hinv150, h_v247⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 dropping h_v246 hinv149 s149 v246
    store_step with CtorSpec.eo_str_2eto_5fre.constant s150 hinv150 h64 as ⟨v248, s151, hinv151, h_v248⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v247 dropping hinv150 s150
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s151 _ _ rfl hinv151 h64 as ⟨v249, s152, hinv152, h_v249⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v247 h_v248 dropping hinv151 s151
    store_step with Store.apply_rep s152 v248 v249 _ _ hinv152 h64 h_v248 h_v249 (by ns_tac) (by ns_tac) as ⟨v250, s153, hinv153, h_v250⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v247 dropping h_v248 h_v249 hinv152 s152 v248 v249
    store_step with ih.eo__24re_5frev_5fmap_5frev s153 v247 v250 _ _ hinv153 h64 (hG.rem hrem) h_v247 h_v250 as ⟨v251, s154, hinv154, h_v251⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 dropping h_v247 h_v250 hinv153 s153 v247 v250
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s154 hinv154 h64 as ⟨v252, s155, hinv155, h_v252⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 dropping hinv154 s154
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s155 hinv155 h64 as ⟨v253, s156, hinv156, h_v253⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 h_v252 dropping hinv155 s155
    step as ⟨e_v254, he_v254⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s156 e_v254 (by rw [he_v254]; rfl) h_v253 h_a0 hinv156 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v254, s157, hinv157, h_v254⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 h_v252 dropping h_v253 he_v254 hinv156 e_v254 s156 v253
    store_step with ih.eo__24str_5fflatten s157 v254 _ hinv157 h64 (hG.rem hrem) h_v254 as ⟨v255, s158, hinv158, h_v255⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 h_v252 dropping h_v254 hinv157 s157 v254
    step as ⟨e_v256, he_v256⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s158 e_v256 (by rw [he_v256]; rfl) h_v252 h_v255 hinv158 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v256, s159, hinv159, h_v256⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 dropping h_v252 h_v255 he_v256 hinv158 e_v256 s158 v252 v255
    store_step with ih.eo__24str_5fre_5fconsume_5frec s159 v245 v251 v256 _ _ _ hinv159 h64 (hG.rem hrem) h_v245 h_v251 h_v256 as ⟨v257, s160, hinv160, h_v257⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v245 h_v251 h_v256 hinv159 s159 v245 v251 v256
    store_step with ih.eo__24str_5fmembership_5fre s160 v257 _ hinv160 h64 (hG.rem hrem) h_v257 as ⟨v258, s161, hinv161, h_v258⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v257 hinv160 s160 v257
    store_step with CtorSpec.eo_str_2eto_5fre.constant s161 hinv161 h64 as ⟨v259, s162, hinv162, h_v259⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v258 dropping hinv161 s161
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s162 _ _ rfl hinv162 h64 as ⟨v260, s163, hinv163, h_v260⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v258 h_v259 dropping hinv162 s162
    store_step with Store.apply_rep s163 v259 v260 _ _ hinv163 h64 h_v259 h_v260 (by ns_tac) (by ns_tac) as ⟨v261, s164, hinv164, h_v261⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v258 dropping h_v259 h_v260 hinv163 s163 v259 v260
    step as ⟨e_v262, he_v262⟩
    store_step with Store.builtin_spec_eq s164 e_v262 (by rw [he_v262]; rfl) h_v258 h_v261 hinv164 h64 as ⟨v262, s165, hinv165, h_v262⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v258 h_v261 he_v262 hinv164 e_v262 s164 v258 v261
    step as ⟨e_v263, he_v263⟩
    store_step with Store.builtin_spec_not s165 e_v263 (by rw [he_v263]; rfl) h_v262 hinv165 h64 as ⟨v263, s166, hinv166, h_v263⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v262 he_v263 hinv165 e_v263 s165 v262
    step as ⟨e_v264, he_v264⟩
    store_step with Store.builtin_spec_and s166 e_v264 (by rw [he_v264]; rfl) h_v240 h_v263 hinv166 h64 as ⟨v264, s167, hinv167, h_v264⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v240 h_v263 he_v264 hinv166 e_v264 s166 v240 v263
    have h_ite_v289 := case_0_eo__24str_5fre_5fconsume_ite_v289 n ih s167 v264 v2 a0 hinv167 h64 (hG.rem hrem) h_v264 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v289 as ⟨v289, s168, hinv168, h_v289⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_ite_v289 h_v264 hinv167 s167 v264
    store_step with ih.eo__24re_5fflatten s168 v239 v289 _ _ hinv168 h64 (hG.rem hrem) h_v239 h_v289 as ⟨v290, s169, hinv169, h_v290⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 dropping h_v239 h_v289 hinv168 s168 v239 v289
    store_step with CtorSpec.eo_str_2eto_5fre.constant s169 hinv169 h64 as ⟨v291, s170, hinv170, h_v291⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v290 dropping hinv169 s169
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s170 _ _ rfl hinv170 h64 as ⟨v292, s171, hinv171, h_v292⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v290 h_v291 dropping hinv170 s170
    store_step with Store.apply_rep s171 v291 v292 _ _ hinv171 h64 h_v291 h_v292 (by ns_tac) (by ns_tac) as ⟨v293, s172, hinv172, h_v293⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v290 dropping h_v291 h_v292 hinv171 s171 v291 v292
    store_step with ih.eo__24re_5frev_5fmap_5frev s172 v290 v293 _ _ hinv172 h64 (hG.rem hrem) h_v290 h_v293 as ⟨v294, s173, hinv173, h_v294⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 dropping h_v290 h_v293 hinv172 s172 v290 v293
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s173 hinv173 h64 as ⟨v295, s174, hinv174, h_v295⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 dropping hinv173 s173
    store_step with Store.literal_boolean_spec s174 true hinv174 h64 as ⟨v296, s175, hinv175, h_v296⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping hinv174 s174
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s175 hinv175 h64 as ⟨v297, s176, hinv176, h_v297⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping hinv175 s175
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s176 hinv176 h64 as ⟨v298, s177, hinv177, h_v298⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v297 dropping hinv176 s176
    step as ⟨e_v299, he_v299⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s177 e_v299 (by rw [he_v299]; rfl) h_v298 h_a0 hinv177 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v299, s178, hinv178, h_v299⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v297 dropping h_v298 he_v299 hinv177 e_v299 s177 v298
    store_step with ih.eo__24str_5fflatten s178 v299 _ hinv178 h64 (hG.rem hrem) h_v299 as ⟨v300, s179, hinv179, h_v300⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v297 dropping h_v299 hinv178 s178 v299
    step as ⟨e_v301, he_v301⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s179 e_v301 (by rw [he_v301]; rfl) h_v297 h_v300 hinv179 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v301, s180, hinv180, h_v301⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v297 h_v300 he_v301 hinv179 e_v301 s179 v297 v300
    store_step with Store.literal_boolean_spec s180 true hinv180 h64 as ⟨v302, s181, hinv181, h_v302⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 dropping hinv180 s180
    store_step with ih.eo__24re_5fflatten s181 v302 v2 _ _ hinv181 h64 (hG.rem hrem) h_v302 h_v2 as ⟨v303, s182, hinv182, h_v303⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 dropping h_v302 hinv181 s181 v302
    store_step with CtorSpec.eo_str_2eto_5fre.constant s182 hinv182 h64 as ⟨v304, s183, hinv183, h_v304⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v303 dropping hinv182 s182
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s183 _ _ rfl hinv183 h64 as ⟨v305, s184, hinv184, h_v305⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v303 h_v304 dropping hinv183 s183
    store_step with Store.apply_rep s184 v304 v305 _ _ hinv184 h64 h_v304 h_v305 (by ns_tac) (by ns_tac) as ⟨v306, s185, hinv185, h_v306⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v303 dropping h_v304 h_v305 hinv184 s184 v304 v305
    store_step with ih.eo__24re_5frev_5fmap_5frev s185 v303 v306 _ _ hinv185 h64 (hG.rem hrem) h_v303 h_v306 as ⟨v307, s186, hinv186, h_v307⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 dropping h_v303 h_v306 hinv185 s185 v303 v306
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s186 hinv186 h64 as ⟨v308, s187, hinv187, h_v308⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 dropping hinv186 s186
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s187 hinv187 h64 as ⟨v309, s188, hinv188, h_v309⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 h_v308 dropping hinv187 s187
    step as ⟨e_v310, he_v310⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s188 e_v310 (by rw [he_v310]; rfl) h_v309 h_a0 hinv188 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v310, s189, hinv189, h_v310⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 h_v308 dropping h_v309 he_v310 hinv188 e_v310 s188 v309
    store_step with ih.eo__24str_5fflatten s189 v310 _ hinv189 h64 (hG.rem hrem) h_v310 as ⟨v311, s190, hinv190, h_v311⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 h_v308 dropping h_v310 hinv189 s189 v310
    step as ⟨e_v312, he_v312⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s190 e_v312 (by rw [he_v312]; rfl) h_v308 h_v311 hinv190 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v312, s191, hinv191, h_v312⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 dropping h_v308 h_v311 he_v312 hinv190 e_v312 s190 v308 v311
    store_step with ih.eo__24str_5fre_5fconsume_5frec s191 v301 v307 v312 _ _ _ hinv191 h64 (hG.rem hrem) h_v301 h_v307 h_v312 as ⟨v313, s192, hinv192, h_v313⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v301 h_v307 h_v312 hinv191 s191 v301 v307 v312
    store_step with ih.eo__24str_5fmembership_5fre s192 v313 _ hinv192 h64 (hG.rem hrem) h_v313 as ⟨v314, s193, hinv193, h_v314⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v313 hinv192 s192 v313
    store_step with CtorSpec.eo_str_2eto_5fre.constant s193 hinv193 h64 as ⟨v315, s194, hinv194, h_v315⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v314 dropping hinv193 s193
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s194 _ _ rfl hinv194 h64 as ⟨v316, s195, hinv195, h_v316⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v314 h_v315 dropping hinv194 s194
    store_step with Store.apply_rep s195 v315 v316 _ _ hinv195 h64 h_v315 h_v316 (by ns_tac) (by ns_tac) as ⟨v317, s196, hinv196, h_v317⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v314 dropping h_v315 h_v316 hinv195 s195 v315 v316
    step as ⟨e_v318, he_v318⟩
    store_step with Store.builtin_spec_eq s196 e_v318 (by rw [he_v318]; rfl) h_v314 h_v317 hinv196 h64 as ⟨v318, s197, hinv197, h_v318⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v314 h_v317 he_v318 hinv196 e_v318 s196 v314 v317
    step as ⟨e_v319, he_v319⟩
    store_step with Store.builtin_spec_not s197 e_v319 (by rw [he_v319]; rfl) h_v318 hinv197 h64 as ⟨v319, s198, hinv198, h_v319⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v318 he_v319 hinv197 e_v319 s197 v318
    step as ⟨e_v320, he_v320⟩
    store_step with Store.builtin_spec_and s198 e_v320 (by rw [he_v320]; rfl) h_v296 h_v319 hinv198 h64 as ⟨v320, s199, hinv199, h_v320⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v296 h_v319 he_v320 hinv198 e_v320 s198 v296 v319
    have h_ite_v344 := case_0_eo__24str_5fre_5fconsume_ite_v344 n ih s199 v320 a0 v2 hinv199 h64 (hG.rem hrem) h_v320 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v344 as ⟨v344, s200, hinv200, h_v344⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_ite_v344 h_v320 hinv199 s199 v320
    step as ⟨e_v345, he_v345⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s200 e_v345 (by rw [he_v345]; rfl) h_v295 h_v344 hinv200 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v345, s201, hinv201, h_v345⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 dropping h_v295 h_v344 he_v345 hinv200 e_v345 s200 v295 v344
    store_step with ih.eo__24str_5fre_5fconsume_5frec s201 v238 v294 v345 _ _ _ hinv201 h64 (hG.rem hrem) h_v238 h_v294 h_v345 as ⟨v346, s202, hinv202, h_v346⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v238 h_v294 h_v345 hinv201 s201 v238 v294 v345
    store_step with ih.eo__24str_5fmembership_5fstr s202 v346 _ hinv202 h64 (hG.rem hrem) h_v346 as ⟨v347, s203, hinv203, h_v347⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v346 hinv202 s202 v346
    store_step with ih.eo__24str_5fcollect s203 v347 _ hinv203 h64 (hG.rem hrem) h_v347 as ⟨v348, s204, hinv204, h_v348⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v347 hinv203 s203 v347
    step as ⟨e_v349, he_v349⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s204 e_v349 (by rw [he_v349]; rfl) h_v187 h_v348 hinv204 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v349, s205, hinv205, h_v349⟩ growing hG carrying h_a0 h_v2 h_v186 dropping h_v187 h_v348 he_v349 hinv204 e_v349 s204 v187 v348
    store_step with Store.apply_mk_rep s205 v186 v349 _ _ hinv205 h64 h_v186 h_v349 as ⟨v350, s206, hinv206, h_v350⟩ growing hG carrying h_a0 h_v2 dropping h_v186 h_v349 hinv205 s205 v186 v349
    store_step with CtorSpec.eo_re_2e_2b_2b.constant s206 hinv206 h64 as ⟨v351, s207, hinv207, h_v351⟩ growing hG carrying h_a0 h_v2 h_v350 dropping hinv206 s206
    store_step with Store.literal_boolean_spec s207 true hinv207 h64 as ⟨v352, s208, hinv208, h_v352⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 dropping hinv207 s207
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s208 hinv208 h64 as ⟨v353, s209, hinv209, h_v353⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 dropping hinv208 s208
    store_step with Store.literal_boolean_spec s209 true hinv209 h64 as ⟨v354, s210, hinv210, h_v354⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping hinv209 s209
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s210 hinv210 h64 as ⟨v355, s211, hinv211, h_v355⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping hinv210 s210
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s211 hinv211 h64 as ⟨v356, s212, hinv212, h_v356⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v355 dropping hinv211 s211
    step as ⟨e_v357, he_v357⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s212 e_v357 (by rw [he_v357]; rfl) h_v356 h_a0 hinv212 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v357, s213, hinv213, h_v357⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v355 dropping h_v356 he_v357 hinv212 e_v357 s212 v356
    store_step with ih.eo__24str_5fflatten s213 v357 _ hinv213 h64 (hG.rem hrem) h_v357 as ⟨v358, s214, hinv214, h_v358⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v355 dropping h_v357 hinv213 s213 v357
    step as ⟨e_v359, he_v359⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s214 e_v359 (by rw [he_v359]; rfl) h_v355 h_v358 hinv214 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v359, s215, hinv215, h_v359⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v355 h_v358 he_v359 hinv214 e_v359 s214 v355 v358
    store_step with Store.literal_boolean_spec s215 true hinv215 h64 as ⟨v360, s216, hinv216, h_v360⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 dropping hinv215 s215
    store_step with ih.eo__24re_5fflatten s216 v360 v2 _ _ hinv216 h64 (hG.rem hrem) h_v360 h_v2 as ⟨v361, s217, hinv217, h_v361⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 dropping h_v360 hinv216 s216 v360
    store_step with CtorSpec.eo_str_2eto_5fre.constant s217 hinv217 h64 as ⟨v362, s218, hinv218, h_v362⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v361 dropping hinv217 s217
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s218 _ _ rfl hinv218 h64 as ⟨v363, s219, hinv219, h_v363⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v361 h_v362 dropping hinv218 s218
    store_step with Store.apply_rep s219 v362 v363 _ _ hinv219 h64 h_v362 h_v363 (by ns_tac) (by ns_tac) as ⟨v364, s220, hinv220, h_v364⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v361 dropping h_v362 h_v363 hinv219 s219 v362 v363
    store_step with ih.eo__24re_5frev_5fmap_5frev s220 v361 v364 _ _ hinv220 h64 (hG.rem hrem) h_v361 h_v364 as ⟨v365, s221, hinv221, h_v365⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 dropping h_v361 h_v364 hinv220 s220 v361 v364
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s221 hinv221 h64 as ⟨v366, s222, hinv222, h_v366⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 dropping hinv221 s221
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s222 hinv222 h64 as ⟨v367, s223, hinv223, h_v367⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 h_v366 dropping hinv222 s222
    step as ⟨e_v368, he_v368⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s223 e_v368 (by rw [he_v368]; rfl) h_v367 h_a0 hinv223 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v368, s224, hinv224, h_v368⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 h_v366 dropping h_v367 he_v368 hinv223 e_v368 s223 v367
    store_step with ih.eo__24str_5fflatten s224 v368 _ hinv224 h64 (hG.rem hrem) h_v368 as ⟨v369, s225, hinv225, h_v369⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 h_v366 dropping h_v368 hinv224 s224 v368
    step as ⟨e_v370, he_v370⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s225 e_v370 (by rw [he_v370]; rfl) h_v366 h_v369 hinv225 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v370, s226, hinv226, h_v370⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 dropping h_v366 h_v369 he_v370 hinv225 e_v370 s225 v366 v369
    store_step with ih.eo__24str_5fre_5fconsume_5frec s226 v359 v365 v370 _ _ _ hinv226 h64 (hG.rem hrem) h_v359 h_v365 h_v370 as ⟨v371, s227, hinv227, h_v371⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v359 h_v365 h_v370 hinv226 s226 v359 v365 v370
    store_step with ih.eo__24str_5fmembership_5fre s227 v371 _ hinv227 h64 (hG.rem hrem) h_v371 as ⟨v372, s228, hinv228, h_v372⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v371 hinv227 s227 v371
    store_step with CtorSpec.eo_str_2eto_5fre.constant s228 hinv228 h64 as ⟨v373, s229, hinv229, h_v373⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v372 dropping hinv228 s228
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s229 _ _ rfl hinv229 h64 as ⟨v374, s230, hinv230, h_v374⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v372 h_v373 dropping hinv229 s229
    store_step with Store.apply_rep s230 v373 v374 _ _ hinv230 h64 h_v373 h_v374 (by ns_tac) (by ns_tac) as ⟨v375, s231, hinv231, h_v375⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v372 dropping h_v373 h_v374 hinv230 s230 v373 v374
    step as ⟨e_v376, he_v376⟩
    store_step with Store.builtin_spec_eq s231 e_v376 (by rw [he_v376]; rfl) h_v372 h_v375 hinv231 h64 as ⟨v376, s232, hinv232, h_v376⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v372 h_v375 he_v376 hinv231 e_v376 s231 v372 v375
    step as ⟨e_v377, he_v377⟩
    store_step with Store.builtin_spec_not s232 e_v377 (by rw [he_v377]; rfl) h_v376 hinv232 h64 as ⟨v377, s233, hinv233, h_v377⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v376 he_v377 hinv232 e_v377 s232 v376
    step as ⟨e_v378, he_v378⟩
    store_step with Store.builtin_spec_and s233 e_v378 (by rw [he_v378]; rfl) h_v354 h_v377 hinv233 h64 as ⟨v378, s234, hinv234, h_v378⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v354 h_v377 he_v378 hinv233 e_v378 s233 v354 v377
    have h_ite_v402 := case_0_eo__24str_5fre_5fconsume_ite_v402 n ih s234 v378 a0 v2 hinv234 h64 (hG.rem hrem) h_v378 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v402 as ⟨v402, s235, hinv235, h_v402⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_ite_v402 h_v378 hinv234 s234 v378
    step as ⟨e_v403, he_v403⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s235 e_v403 (by rw [he_v403]; rfl) h_v353 h_v402 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v403, s236, hinv236, h_v403⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 dropping h_v353 h_v402 he_v403 hinv235 e_v403 s235 v353 v402
    store_step with Store.literal_boolean_spec s236 true hinv236 h64 as ⟨v404, s237, hinv237, h_v404⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 dropping hinv236 s236
    store_step with Store.literal_boolean_spec s237 true hinv237 h64 as ⟨v405, s238, hinv238, h_v405⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping hinv237 s237
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s238 hinv238 h64 as ⟨v406, s239, hinv239, h_v406⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping hinv238 s238
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s239 hinv239 h64 as ⟨v407, s240, hinv240, h_v407⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v406 dropping hinv239 s239
    step as ⟨e_v408, he_v408⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s240 e_v408 (by rw [he_v408]; rfl) h_v407 h_a0 hinv240 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v408, s241, hinv241, h_v408⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v406 dropping h_v407 he_v408 hinv240 e_v408 s240 v407
    store_step with ih.eo__24str_5fflatten s241 v408 _ hinv241 h64 (hG.rem hrem) h_v408 as ⟨v409, s242, hinv242, h_v409⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v406 dropping h_v408 hinv241 s241 v408
    step as ⟨e_v410, he_v410⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s242 e_v410 (by rw [he_v410]; rfl) h_v406 h_v409 hinv242 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v410, s243, hinv243, h_v410⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v406 h_v409 he_v410 hinv242 e_v410 s242 v406 v409
    store_step with Store.literal_boolean_spec s243 true hinv243 h64 as ⟨v411, s244, hinv244, h_v411⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 dropping hinv243 s243
    store_step with ih.eo__24re_5fflatten s244 v411 v2 _ _ hinv244 h64 (hG.rem hrem) h_v411 h_v2 as ⟨v412, s245, hinv245, h_v412⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 dropping h_v411 hinv244 s244 v411
    store_step with CtorSpec.eo_str_2eto_5fre.constant s245 hinv245 h64 as ⟨v413, s246, hinv246, h_v413⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v412 dropping hinv245 s245
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s246 _ _ rfl hinv246 h64 as ⟨v414, s247, hinv247, h_v414⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v412 h_v413 dropping hinv246 s246
    store_step with Store.apply_rep s247 v413 v414 _ _ hinv247 h64 h_v413 h_v414 (by ns_tac) (by ns_tac) as ⟨v415, s248, hinv248, h_v415⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v412 dropping h_v413 h_v414 hinv247 s247 v413 v414
    store_step with ih.eo__24re_5frev_5fmap_5frev s248 v412 v415 _ _ hinv248 h64 (hG.rem hrem) h_v412 h_v415 as ⟨v416, s249, hinv249, h_v416⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 dropping h_v412 h_v415 hinv248 s248 v412 v415
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s249 hinv249 h64 as ⟨v417, s250, hinv250, h_v417⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 dropping hinv249 s249
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s250 hinv250 h64 as ⟨v418, s251, hinv251, h_v418⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 h_v417 dropping hinv250 s250
    step as ⟨e_v419, he_v419⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s251 e_v419 (by rw [he_v419]; rfl) h_v418 h_a0 hinv251 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v419, s252, hinv252, h_v419⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 h_v417 dropping h_v418 he_v419 hinv251 e_v419 s251 v418
    store_step with ih.eo__24str_5fflatten s252 v419 _ hinv252 h64 (hG.rem hrem) h_v419 as ⟨v420, s253, hinv253, h_v420⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 h_v417 dropping h_v419 hinv252 s252 v419
    step as ⟨e_v421, he_v421⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s253 e_v421 (by rw [he_v421]; rfl) h_v417 h_v420 hinv253 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v421, s254, hinv254, h_v421⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 dropping h_v417 h_v420 he_v421 hinv253 e_v421 s253 v417 v420
    store_step with ih.eo__24str_5fre_5fconsume_5frec s254 v410 v416 v421 _ _ _ hinv254 h64 (hG.rem hrem) h_v410 h_v416 h_v421 as ⟨v422, s255, hinv255, h_v422⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v410 h_v416 h_v421 hinv254 s254 v410 v416 v421
    store_step with ih.eo__24str_5fmembership_5fre s255 v422 _ hinv255 h64 (hG.rem hrem) h_v422 as ⟨v423, s256, hinv256, h_v423⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v422 hinv255 s255 v422
    store_step with CtorSpec.eo_str_2eto_5fre.constant s256 hinv256 h64 as ⟨v424, s257, hinv257, h_v424⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v423 dropping hinv256 s256
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s257 _ _ rfl hinv257 h64 as ⟨v425, s258, hinv258, h_v425⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v423 h_v424 dropping hinv257 s257
    store_step with Store.apply_rep s258 v424 v425 _ _ hinv258 h64 h_v424 h_v425 (by ns_tac) (by ns_tac) as ⟨v426, s259, hinv259, h_v426⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v423 dropping h_v424 h_v425 hinv258 s258 v424 v425
    step as ⟨e_v427, he_v427⟩
    store_step with Store.builtin_spec_eq s259 e_v427 (by rw [he_v427]; rfl) h_v423 h_v426 hinv259 h64 as ⟨v427, s260, hinv260, h_v427⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v423 h_v426 he_v427 hinv259 e_v427 s259 v423 v426
    step as ⟨e_v428, he_v428⟩
    store_step with Store.builtin_spec_not s260 e_v428 (by rw [he_v428]; rfl) h_v427 hinv260 h64 as ⟨v428, s261, hinv261, h_v428⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v427 he_v428 hinv260 e_v428 s260 v427
    step as ⟨e_v429, he_v429⟩
    store_step with Store.builtin_spec_and s261 e_v429 (by rw [he_v429]; rfl) h_v405 h_v428 hinv261 h64 as ⟨v429, s262, hinv262, h_v429⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v405 h_v428 he_v429 hinv261 e_v429 s261 v405 v428
    have h_ite_v454 := case_0_eo__24str_5fre_5fconsume_ite_v454 n ih s262 v429 v2 a0 hinv262 h64 (hG.rem hrem) h_v429 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v454 as ⟨v454, s263, hinv263, h_v454⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_ite_v454 h_v429 hinv262 s262 v429
    store_step with ih.eo__24re_5fflatten s263 v404 v454 _ _ hinv263 h64 (hG.rem hrem) h_v404 h_v454 as ⟨v455, s264, hinv264, h_v455⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 dropping h_v404 h_v454 hinv263 s263 v404 v454
    store_step with CtorSpec.eo_str_2eto_5fre.constant s264 hinv264 h64 as ⟨v456, s265, hinv265, h_v456⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v455 dropping hinv264 s264
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s265 _ _ rfl hinv265 h64 as ⟨v457, s266, hinv266, h_v457⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v455 h_v456 dropping hinv265 s265
    store_step with Store.apply_rep s266 v456 v457 _ _ hinv266 h64 h_v456 h_v457 (by ns_tac) (by ns_tac) as ⟨v458, s267, hinv267, h_v458⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v455 dropping h_v456 h_v457 hinv266 s266 v456 v457
    store_step with ih.eo__24re_5frev_5fmap_5frev s267 v455 v458 _ _ hinv267 h64 (hG.rem hrem) h_v455 h_v458 as ⟨v459, s268, hinv268, h_v459⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 dropping h_v455 h_v458 hinv267 s267 v455 v458
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s268 hinv268 h64 as ⟨v460, s269, hinv269, h_v460⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 dropping hinv268 s268
    store_step with Store.literal_boolean_spec s269 true hinv269 h64 as ⟨v461, s270, hinv270, h_v461⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping hinv269 s269
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s270 hinv270 h64 as ⟨v462, s271, hinv271, h_v462⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping hinv270 s270
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s271 hinv271 h64 as ⟨v463, s272, hinv272, h_v463⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v462 dropping hinv271 s271
    step as ⟨e_v464, he_v464⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s272 e_v464 (by rw [he_v464]; rfl) h_v463 h_a0 hinv272 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v464, s273, hinv273, h_v464⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v462 dropping h_v463 he_v464 hinv272 e_v464 s272 v463
    store_step with ih.eo__24str_5fflatten s273 v464 _ hinv273 h64 (hG.rem hrem) h_v464 as ⟨v465, s274, hinv274, h_v465⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v462 dropping h_v464 hinv273 s273 v464
    step as ⟨e_v466, he_v466⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s274 e_v466 (by rw [he_v466]; rfl) h_v462 h_v465 hinv274 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v466, s275, hinv275, h_v466⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v462 h_v465 he_v466 hinv274 e_v466 s274 v462 v465
    store_step with Store.literal_boolean_spec s275 true hinv275 h64 as ⟨v467, s276, hinv276, h_v467⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 dropping hinv275 s275
    store_step with ih.eo__24re_5fflatten s276 v467 v2 _ _ hinv276 h64 (hG.rem hrem) h_v467 h_v2 as ⟨v468, s277, hinv277, h_v468⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 dropping h_v467 hinv276 s276 v467
    store_step with CtorSpec.eo_str_2eto_5fre.constant s277 hinv277 h64 as ⟨v469, s278, hinv278, h_v469⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v468 dropping hinv277 s277
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s278 _ _ rfl hinv278 h64 as ⟨v470, s279, hinv279, h_v470⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v468 h_v469 dropping hinv278 s278
    store_step with Store.apply_rep s279 v469 v470 _ _ hinv279 h64 h_v469 h_v470 (by ns_tac) (by ns_tac) as ⟨v471, s280, hinv280, h_v471⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v468 dropping h_v469 h_v470 hinv279 s279 v469 v470
    store_step with ih.eo__24re_5frev_5fmap_5frev s280 v468 v471 _ _ hinv280 h64 (hG.rem hrem) h_v468 h_v471 as ⟨v472, s281, hinv281, h_v472⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 dropping h_v468 h_v471 hinv280 s280 v468 v471
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s281 hinv281 h64 as ⟨v473, s282, hinv282, h_v473⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 dropping hinv281 s281
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s282 hinv282 h64 as ⟨v474, s283, hinv283, h_v474⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 h_v473 dropping hinv282 s282
    step as ⟨e_v475, he_v475⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s283 e_v475 (by rw [he_v475]; rfl) h_v474 h_a0 hinv283 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v475, s284, hinv284, h_v475⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 h_v473 dropping h_v474 he_v475 hinv283 e_v475 s283 v474
    store_step with ih.eo__24str_5fflatten s284 v475 _ hinv284 h64 (hG.rem hrem) h_v475 as ⟨v476, s285, hinv285, h_v476⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 h_v473 dropping h_v475 hinv284 s284 v475
    step as ⟨e_v477, he_v477⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s285 e_v477 (by rw [he_v477]; rfl) h_v473 h_v476 hinv285 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v477, s286, hinv286, h_v477⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 dropping h_v473 h_v476 he_v477 hinv285 e_v477 s285 v473 v476
    store_step with ih.eo__24str_5fre_5fconsume_5frec s286 v466 v472 v477 _ _ _ hinv286 h64 (hG.rem hrem) h_v466 h_v472 h_v477 as ⟨v478, s287, hinv287, h_v478⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v466 h_v472 h_v477 hinv286 s286 v466 v472 v477
    store_step with ih.eo__24str_5fmembership_5fre s287 v478 _ hinv287 h64 (hG.rem hrem) h_v478 as ⟨v479, s288, hinv288, h_v479⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v478 hinv287 s287 v478
    store_step with CtorSpec.eo_str_2eto_5fre.constant s288 hinv288 h64 as ⟨v480, s289, hinv289, h_v480⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v479 dropping hinv288 s288
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s289 _ _ rfl hinv289 h64 as ⟨v481, s290, hinv290, h_v481⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v479 h_v480 dropping hinv289 s289
    store_step with Store.apply_rep s290 v480 v481 _ _ hinv290 h64 h_v480 h_v481 (by ns_tac) (by ns_tac) as ⟨v482, s291, hinv291, h_v482⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v479 dropping h_v480 h_v481 hinv290 s290 v480 v481
    step as ⟨e_v483, he_v483⟩
    store_step with Store.builtin_spec_eq s291 e_v483 (by rw [he_v483]; rfl) h_v479 h_v482 hinv291 h64 as ⟨v483, s292, hinv292, h_v483⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v479 h_v482 he_v483 hinv291 e_v483 s291 v479 v482
    step as ⟨e_v484, he_v484⟩
    store_step with Store.builtin_spec_not s292 e_v484 (by rw [he_v484]; rfl) h_v483 hinv292 h64 as ⟨v484, s293, hinv293, h_v484⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v483 he_v484 hinv292 e_v484 s292 v483
    step as ⟨e_v485, he_v485⟩
    store_step with Store.builtin_spec_and s293 e_v485 (by rw [he_v485]; rfl) h_v461 h_v484 hinv293 h64 as ⟨v485, s294, hinv294, h_v485⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v461 h_v484 he_v485 hinv293 e_v485 s293 v461 v484
    have h_ite_v509 := case_0_eo__24str_5fre_5fconsume_ite_v509 n ih s294 v485 a0 v2 hinv294 h64 (hG.rem hrem) h_v485 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v509 as ⟨v509, s295, hinv295, h_v509⟩ growing hG carrying h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_a0 h_ite_v509 h_v2 h_v485 hinv294 s294 v2 v485
    step as ⟨e_v510, he_v510⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s295 e_v510 (by rw [he_v510]; rfl) h_v460 h_v509 hinv295 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v510, s296, hinv296, h_v510⟩ growing hG carrying h_v350 h_v351 h_v352 h_v403 h_v459 dropping h_v460 h_v509 he_v510 hinv295 e_v510 s295 v460 v509
    store_step with ih.eo__24str_5fre_5fconsume_5frec s296 v403 v459 v510 _ _ _ hinv296 h64 (hG.rem hrem) h_v403 h_v459 h_v510 as ⟨v511, s297, hinv297, h_v511⟩ growing hG carrying h_v350 h_v351 h_v352 dropping h_v403 h_v459 h_v510 hinv296 s296 v403 v459 v510
    store_step with ih.eo__24str_5fmembership_5fre s297 v511 _ hinv297 h64 (hG.rem hrem) h_v511 as ⟨v512, s298, hinv298, h_v512⟩ growing hG carrying h_v350 h_v351 h_v352 dropping h_v511 hinv297 s297 v511
    store_step with ih.eo__24re_5funflatten s298 v352 v512 _ _ hinv298 h64 (hG.rem hrem) h_v352 h_v512 as ⟨v513, s299, hinv299, h_v513⟩ growing hG carrying h_v350 h_v351 dropping h_v352 h_v512 hinv298 s298 v352 v512
    step as ⟨e_v514, he_v514⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s299 e_v514 (by rw [he_v514]; rfl) h_v351 h_v513 hinv299 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v514, s300, hinv300, h_v514⟩ growing hG carrying h_v350 dropping h_v351 h_v513 he_v514 hinv299 e_v514 s299 v351 v513
    store_step with Store.apply_mk_rep s300 v350 v514 _ _ hinv300 h64 h_v350 h_v514 as ⟨v515, s301, hinv301, h_v515⟩ growing hG carrying dropping h_v350 h_v514 hinv300 s300 v350 v514
    ite_done hinv301 hG with (eo_ite_false_rep _ hx_185 h_v515)
  · ite_branch hbv_185
    ite_stuck hinv111 hG with hx_185

set_option maxHeartbeats 4170000 in
/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v517 (n : Nat) (ih : Specs n) (s20 : Store) (v22 a0 v2 : Term) {x_v22 x_a0 x_v2 : Eo.Term}
    (hinv20 : s20.Inv) (h64 : Platform64) (hrem : s20.remaining ≤ n) (h_v22 : Represents.rep s20 v22 x_v22) (h_a0 : Represents.rep s20 a0 x_a0) (h_v2 : Represents.rep s20 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_41_eo__24str_5fre_5fconsume s20 v22 a0 v2 ⦃ r s' => s'.Inv ∧ s20.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v22 (Eo.Term.Boolean false) (Eo.__eo_ite (Eo.__eo_eq (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))) (Eo.Term.Boolean false)) (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_41_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s20
  rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
  · ite_branch hbv_23
    store_step with Store.literal_boolean_spec s20 false hinv20 h64 as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_a0 h_v2 dropping h_v22
    ite_done hinv21 hG with (eo_ite_true_rep _ hx_23 h_v23)
  · ite_branch hbv_23
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s20 hinv20 h64 as ⟨v24, s21, hinv21, h_v24⟩ growing hG carrying h_a0 h_v2 dropping h_v22
    store_step with Store.literal_boolean_spec s21 true hinv21 h64 as ⟨v25, s22, hinv22, h_v25⟩ growing hG carrying h_a0 h_v2 h_v24 dropping hinv21 s21
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v26, s23, hinv23, h_v26⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping hinv22 s22
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v27, s24, hinv24, h_v27⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v26 dropping hinv23 s23
    step as ⟨e_v28, he_v28⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v28 (by rw [he_v28]; rfl) h_v27 h_a0 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v28, s25, hinv25, h_v28⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v26 dropping h_v27 he_v28 hinv24 e_v28 s24 v27
    store_step with ih.eo__24str_5fflatten s25 v28 _ hinv25 h64 (hG.rem hrem) h_v28 as ⟨v29, s26, hinv26, h_v29⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v26 dropping h_v28 hinv25 s25 v28
    step as ⟨e_v30, he_v30⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v30 (by rw [he_v30]; rfl) h_v26 h_v29 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v30, s27, hinv27, h_v30⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v26 h_v29 he_v30 hinv26 e_v30 s26 v26 v29
    store_step with Store.literal_boolean_spec s27 true hinv27 h64 as ⟨v31, s28, hinv28, h_v31⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 dropping hinv27 s27
    store_step with ih.eo__24re_5fflatten s28 v31 v2 _ _ hinv28 h64 (hG.rem hrem) h_v31 h_v2 as ⟨v32, s29, hinv29, h_v32⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 dropping h_v31 hinv28 s28 v31
    store_step with CtorSpec.eo_str_2eto_5fre.constant s29 hinv29 h64 as ⟨v33, s30, hinv30, h_v33⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v32 dropping hinv29 s29
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s30 _ _ rfl hinv30 h64 as ⟨v34, s31, hinv31, h_v34⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v32 h_v33 dropping hinv30 s30
    store_step with Store.apply_rep s31 v33 v34 _ _ hinv31 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s32, hinv32, h_v35⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v32 dropping h_v33 h_v34 hinv31 s31 v33 v34
    store_step with ih.eo__24re_5frev_5fmap_5frev s32 v32 v35 _ _ hinv32 h64 (hG.rem hrem) h_v32 h_v35 as ⟨v36, s33, hinv33, h_v36⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 dropping h_v32 h_v35 hinv32 s32 v32 v35
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s33 hinv33 h64 as ⟨v37, s34, hinv34, h_v37⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 dropping hinv33 s33
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v38, s35, hinv35, h_v38⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 h_v37 dropping hinv34 s34
    step as ⟨e_v39, he_v39⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s35 e_v39 (by rw [he_v39]; rfl) h_v38 h_a0 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v39, s36, hinv36, h_v39⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 h_v37 dropping h_v38 he_v39 hinv35 e_v39 s35 v38
    store_step with ih.eo__24str_5fflatten s36 v39 _ hinv36 h64 (hG.rem hrem) h_v39 as ⟨v40, s37, hinv37, h_v40⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 h_v37 dropping h_v39 hinv36 s36 v39
    step as ⟨e_v41, he_v41⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s37 e_v41 (by rw [he_v41]; rfl) h_v37 h_v40 hinv37 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v41, s38, hinv38, h_v41⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 dropping h_v37 h_v40 he_v41 hinv37 e_v41 s37 v37 v40
    store_step with ih.eo__24str_5fre_5fconsume_5frec s38 v30 v36 v41 _ _ _ hinv38 h64 (hG.rem hrem) h_v30 h_v36 h_v41 as ⟨v42, s39, hinv39, h_v42⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v30 h_v36 h_v41 hinv38 s38 v30 v36 v41
    store_step with ih.eo__24str_5fmembership_5fre s39 v42 _ hinv39 h64 (hG.rem hrem) h_v42 as ⟨v43, s40, hinv40, h_v43⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v42 hinv39 s39 v42
    store_step with CtorSpec.eo_str_2eto_5fre.constant s40 hinv40 h64 as ⟨v44, s41, hinv41, h_v44⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v43 dropping hinv40 s40
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s41 _ _ rfl hinv41 h64 as ⟨v45, s42, hinv42, h_v45⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v43 h_v44 dropping hinv41 s41
    store_step with Store.apply_rep s42 v44 v45 _ _ hinv42 h64 h_v44 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s43, hinv43, h_v46⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v43 dropping h_v44 h_v45 hinv42 s42 v44 v45
    step as ⟨e_v47, he_v47⟩
    store_step with Store.builtin_spec_eq s43 e_v47 (by rw [he_v47]; rfl) h_v43 h_v46 hinv43 h64 as ⟨v47, s44, hinv44, h_v47⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v43 h_v46 he_v47 hinv43 e_v47 s43 v43 v46
    step as ⟨e_v48, he_v48⟩
    store_step with Store.builtin_spec_not s44 e_v48 (by rw [he_v48]; rfl) h_v47 hinv44 h64 as ⟨v48, s45, hinv45, h_v48⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v47 he_v48 hinv44 e_v48 s44 v47
    step as ⟨e_v49, he_v49⟩
    store_step with Store.builtin_spec_and s45 e_v49 (by rw [he_v49]; rfl) h_v25 h_v48 hinv45 h64 as ⟨v49, s46, hinv46, h_v49⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v25 h_v48 he_v49 hinv45 e_v49 s45 v25 v48
    have h_ite_v73 := (show if_1_eo__24str_5fre_5fconsume s46 v49 a0 v2 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_1_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s46
      rcases Store.boolean_value_term h_v49 with ⟨hx_50, hbv_50⟩ | ⟨hx_50, hbv_50⟩ | ⟨hx_50, hbv_50⟩
      · ite_branch hbv_50
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v50, s47, hinv47, h_v50⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v49 v49
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v51, s48, hinv48, h_v51⟩ growing hG carrying h_a0 h_v2 h_v24 h_v50 dropping
        step as ⟨e_v52, he_v52⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v52 (by rw [he_v52]; rfl) h_v51 h_a0 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v52, s49, hinv49, h_v52⟩ growing hG carrying h_a0 h_v2 h_v24 h_v50 dropping h_v51 he_v52 e_v52 v51
        store_step with ih.eo__24str_5fflatten s49 v52 _ hinv49 h64 (hG.rem hrem) h_v52 as ⟨v53, s50, hinv50, h_v53⟩ growing hG carrying h_a0 h_v2 h_v24 h_v50 dropping h_v52 v52
        step as ⟨e_v54, he_v54⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v54 (by rw [he_v54]; rfl) h_v50 h_v53 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v54, s51, hinv51, h_v54⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v50 h_v53 he_v54 e_v54 v50 v53
        ite_done hinv51 hG with (eo_ite_true_rep _ hx_50 h_v54)
      · ite_branch hbv_50
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v55, s47, hinv47, h_v55⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v49 v49
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v56, s48, hinv48, h_v56⟩ growing hG carrying h_a0 h_v2 h_v24 h_v55 dropping
        step as ⟨e_v57, he_v57⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v57 (by rw [he_v57]; rfl) h_v56 h_a0 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s49, hinv49, h_v57⟩ growing hG carrying h_a0 h_v2 h_v24 h_v55 dropping h_v56 he_v57 e_v57 v56
        store_step with ih.eo__24str_5fflatten s49 v57 _ hinv49 h64 (hG.rem hrem) h_v57 as ⟨v58, s50, hinv50, h_v58⟩ growing hG carrying h_a0 h_v2 h_v24 h_v55 dropping h_v57 v57
        step as ⟨e_v59, he_v59⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v59 (by rw [he_v59]; rfl) h_v55 h_v58 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v59, s51, hinv51, h_v59⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v55 h_v58 he_v59 e_v59 v55 v58
        store_step with Store.literal_boolean_spec s51 true hinv51 h64 as ⟨v60, s52, hinv52, h_v60⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 dropping
        store_step with ih.eo__24re_5fflatten s52 v60 v2 _ _ hinv52 h64 (hG.rem hrem) h_v60 h_v2 as ⟨v61, s53, hinv53, h_v61⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 dropping h_v60 v60
        store_step with CtorSpec.eo_str_2eto_5fre.constant s53 hinv53 h64 as ⟨v62, s54, hinv54, h_v62⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v61 dropping
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s54 _ _ rfl hinv54 h64 as ⟨v63, s55, hinv55, h_v63⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v61 h_v62 dropping
        store_step with Store.apply_rep s55 v62 v63 _ _ hinv55 h64 h_v62 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s56, hinv56, h_v64⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v61 dropping h_v62 h_v63 v62 v63
        store_step with ih.eo__24re_5frev_5fmap_5frev s56 v61 v64 _ _ hinv56 h64 (hG.rem hrem) h_v61 h_v64 as ⟨v65, s57, hinv57, h_v65⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 dropping h_v61 h_v64 v61 v64
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v66, s58, hinv58, h_v66⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s58 hinv58 h64 as ⟨v67, s59, hinv59, h_v67⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 h_v66 dropping
        step as ⟨e_v68, he_v68⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s59 e_v68 (by rw [he_v68]; rfl) h_v67 h_a0 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v68, s60, hinv60, h_v68⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 h_v66 dropping h_v67 he_v68 e_v68 v67
        store_step with ih.eo__24str_5fflatten s60 v68 _ hinv60 h64 (hG.rem hrem) h_v68 as ⟨v69, s61, hinv61, h_v69⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 h_v66 dropping h_v68 v68
        step as ⟨e_v70, he_v70⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s61 e_v70 (by rw [he_v70]; rfl) h_v66 h_v69 hinv61 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v70, s62, hinv62, h_v70⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 dropping h_v66 h_v69 he_v70 e_v70 v66 v69
        store_step with ih.eo__24str_5fre_5fconsume_5frec s62 v59 v65 v70 _ _ _ hinv62 h64 (hG.rem hrem) h_v59 h_v65 h_v70 as ⟨v71, s63, hinv63, h_v71⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v59 h_v65 h_v70 v59 v65 v70
        store_step with ih.eo__24str_5fmembership_5fstr s63 v71 _ hinv63 h64 (hG.rem hrem) h_v71 as ⟨v72, s64, hinv64, h_v72⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v71 v71
        ite_done hinv64 hG with (eo_ite_false_rep _ hx_50 h_v72)
      · ite_branch hbv_50
        ite_stuck hinv46 hG with hx_50)
    store_step with h_ite_v73 as ⟨v73, s47, hinv47, h_v73⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_ite_v73 h_v49 hinv46 s46 v49
    step as ⟨e_v74, he_v74⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v74 (by rw [he_v74]; rfl) h_v24 h_v73 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v74, s48, hinv48, h_v74⟩ growing hG carrying h_a0 h_v2 dropping h_v24 h_v73 he_v74 hinv47 e_v74 s47 v24 v73
    store_step with Store.literal_boolean_spec s48 true hinv48 h64 as ⟨v75, s49, hinv49, h_v75⟩ growing hG carrying h_a0 h_v2 h_v74 dropping hinv48 s48
    store_step with Store.literal_boolean_spec s49 true hinv49 h64 as ⟨v76, s50, hinv50, h_v76⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping hinv49 s49
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v77, s51, hinv51, h_v77⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping hinv50 s50
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v78, s52, hinv52, h_v78⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v77 dropping hinv51 s51
    step as ⟨e_v79, he_v79⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v79 (by rw [he_v79]; rfl) h_v78 h_a0 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v79, s53, hinv53, h_v79⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v77 dropping h_v78 he_v79 hinv52 e_v79 s52 v78
    store_step with ih.eo__24str_5fflatten s53 v79 _ hinv53 h64 (hG.rem hrem) h_v79 as ⟨v80, s54, hinv54, h_v80⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v77 dropping h_v79 hinv53 s53 v79
    step as ⟨e_v81, he_v81⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v81 (by rw [he_v81]; rfl) h_v77 h_v80 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v81, s55, hinv55, h_v81⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v77 h_v80 he_v81 hinv54 e_v81 s54 v77 v80
    store_step with Store.literal_boolean_spec s55 true hinv55 h64 as ⟨v82, s56, hinv56, h_v82⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 dropping hinv55 s55
    store_step with ih.eo__24re_5fflatten s56 v82 v2 _ _ hinv56 h64 (hG.rem hrem) h_v82 h_v2 as ⟨v83, s57, hinv57, h_v83⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 dropping h_v82 hinv56 s56 v82
    store_step with CtorSpec.eo_str_2eto_5fre.constant s57 hinv57 h64 as ⟨v84, s58, hinv58, h_v84⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v83 dropping hinv57 s57
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s58 _ _ rfl hinv58 h64 as ⟨v85, s59, hinv59, h_v85⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v83 h_v84 dropping hinv58 s58
    store_step with Store.apply_rep s59 v84 v85 _ _ hinv59 h64 h_v84 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s60, hinv60, h_v86⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v83 dropping h_v84 h_v85 hinv59 s59 v84 v85
    store_step with ih.eo__24re_5frev_5fmap_5frev s60 v83 v86 _ _ hinv60 h64 (hG.rem hrem) h_v83 h_v86 as ⟨v87, s61, hinv61, h_v87⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 dropping h_v83 h_v86 hinv60 s60 v83 v86
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s61 hinv61 h64 as ⟨v88, s62, hinv62, h_v88⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 dropping hinv61 s61
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s62 hinv62 h64 as ⟨v89, s63, hinv63, h_v89⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 h_v88 dropping hinv62 s62
    step as ⟨e_v90, he_v90⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s63 e_v90 (by rw [he_v90]; rfl) h_v89 h_a0 hinv63 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v90, s64, hinv64, h_v90⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 h_v88 dropping h_v89 he_v90 hinv63 e_v90 s63 v89
    store_step with ih.eo__24str_5fflatten s64 v90 _ hinv64 h64 (hG.rem hrem) h_v90 as ⟨v91, s65, hinv65, h_v91⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 h_v88 dropping h_v90 hinv64 s64 v90
    step as ⟨e_v92, he_v92⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s65 e_v92 (by rw [he_v92]; rfl) h_v88 h_v91 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v92, s66, hinv66, h_v92⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 dropping h_v88 h_v91 he_v92 hinv65 e_v92 s65 v88 v91
    store_step with ih.eo__24str_5fre_5fconsume_5frec s66 v81 v87 v92 _ _ _ hinv66 h64 (hG.rem hrem) h_v81 h_v87 h_v92 as ⟨v93, s67, hinv67, h_v93⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v81 h_v87 h_v92 hinv66 s66 v81 v87 v92
    store_step with ih.eo__24str_5fmembership_5fre s67 v93 _ hinv67 h64 (hG.rem hrem) h_v93 as ⟨v94, s68, hinv68, h_v94⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v93 hinv67 s67 v93
    store_step with CtorSpec.eo_str_2eto_5fre.constant s68 hinv68 h64 as ⟨v95, s69, hinv69, h_v95⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v94 dropping hinv68 s68
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s69 _ _ rfl hinv69 h64 as ⟨v96, s70, hinv70, h_v96⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v94 h_v95 dropping hinv69 s69
    store_step with Store.apply_rep s70 v95 v96 _ _ hinv70 h64 h_v95 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s71, hinv71, h_v97⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v94 dropping h_v95 h_v96 hinv70 s70 v95 v96
    step as ⟨e_v98, he_v98⟩
    store_step with Store.builtin_spec_eq s71 e_v98 (by rw [he_v98]; rfl) h_v94 h_v97 hinv71 h64 as ⟨v98, s72, hinv72, h_v98⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v94 h_v97 he_v98 hinv71 e_v98 s71 v94 v97
    step as ⟨e_v99, he_v99⟩
    store_step with Store.builtin_spec_not s72 e_v99 (by rw [he_v99]; rfl) h_v98 hinv72 h64 as ⟨v99, s73, hinv73, h_v99⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v98 he_v99 hinv72 e_v99 s72 v98
    step as ⟨e_v100, he_v100⟩
    store_step with Store.builtin_spec_and s73 e_v100 (by rw [he_v100]; rfl) h_v76 h_v99 hinv73 h64 as ⟨v100, s74, hinv74, h_v100⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v76 h_v99 he_v100 hinv73 e_v100 s73 v76 v99
    have h_ite_v125 := case_0_eo__24str_5fre_5fconsume_ite_v125 n ih s74 v100 v2 a0 hinv74 h64 (hG.rem hrem) h_v100 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v125 as ⟨v125, s75, hinv75, h_v125⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_ite_v125 h_v100 hinv74 s74 v100
    store_step with ih.eo__24re_5fflatten s75 v75 v125 _ _ hinv75 h64 (hG.rem hrem) h_v75 h_v125 as ⟨v126, s76, hinv76, h_v126⟩ growing hG carrying h_a0 h_v2 h_v74 dropping h_v125 h_v75 hinv75 s75 v125 v75
    store_step with CtorSpec.eo_str_2eto_5fre.constant s76 hinv76 h64 as ⟨v127, s77, hinv77, h_v127⟩ growing hG carrying h_a0 h_v2 h_v74 h_v126 dropping hinv76 s76
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s77 _ _ rfl hinv77 h64 as ⟨v128, s78, hinv78, h_v128⟩ growing hG carrying h_a0 h_v2 h_v74 h_v126 h_v127 dropping hinv77 s77
    store_step with Store.apply_rep s78 v127 v128 _ _ hinv78 h64 h_v127 h_v128 (by ns_tac) (by ns_tac) as ⟨v129, s79, hinv79, h_v129⟩ growing hG carrying h_a0 h_v2 h_v74 h_v126 dropping h_v127 h_v128 hinv78 s78 v127 v128
    store_step with ih.eo__24re_5frev_5fmap_5frev s79 v126 v129 _ _ hinv79 h64 (hG.rem hrem) h_v126 h_v129 as ⟨v130, s80, hinv80, h_v130⟩ growing hG carrying h_a0 h_v2 h_v74 dropping h_v126 h_v129 hinv79 s79 v126 v129
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v131, s81, hinv81, h_v131⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 dropping hinv80 s80
    store_step with Store.literal_boolean_spec s81 true hinv81 h64 as ⟨v132, s82, hinv82, h_v132⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping hinv81 s81
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v133, s83, hinv83, h_v133⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping hinv82 s82
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v134, s84, hinv84, h_v134⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v133 dropping hinv83 s83
    step as ⟨e_v135, he_v135⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v135 (by rw [he_v135]; rfl) h_v134 h_a0 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v135, s85, hinv85, h_v135⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v133 dropping h_v134 he_v135 hinv84 e_v135 s84 v134
    store_step with ih.eo__24str_5fflatten s85 v135 _ hinv85 h64 (hG.rem hrem) h_v135 as ⟨v136, s86, hinv86, h_v136⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v133 dropping h_v135 hinv85 s85 v135
    step as ⟨e_v137, he_v137⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s86 e_v137 (by rw [he_v137]; rfl) h_v133 h_v136 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v137, s87, hinv87, h_v137⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v133 h_v136 he_v137 hinv86 e_v137 s86 v133 v136
    store_step with Store.literal_boolean_spec s87 true hinv87 h64 as ⟨v138, s88, hinv88, h_v138⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 dropping hinv87 s87
    store_step with ih.eo__24re_5fflatten s88 v138 v2 _ _ hinv88 h64 (hG.rem hrem) h_v138 h_v2 as ⟨v139, s89, hinv89, h_v139⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 dropping h_v138 hinv88 s88 v138
    store_step with CtorSpec.eo_str_2eto_5fre.constant s89 hinv89 h64 as ⟨v140, s90, hinv90, h_v140⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v139 dropping hinv89 s89
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s90 _ _ rfl hinv90 h64 as ⟨v141, s91, hinv91, h_v141⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v139 h_v140 dropping hinv90 s90
    store_step with Store.apply_rep s91 v140 v141 _ _ hinv91 h64 h_v140 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s92, hinv92, h_v142⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v139 dropping h_v140 h_v141 hinv91 s91 v140 v141
    store_step with ih.eo__24re_5frev_5fmap_5frev s92 v139 v142 _ _ hinv92 h64 (hG.rem hrem) h_v139 h_v142 as ⟨v143, s93, hinv93, h_v143⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 dropping h_v139 h_v142 hinv92 s92 v139 v142
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s93 hinv93 h64 as ⟨v144, s94, hinv94, h_v144⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 dropping hinv93 s93
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s94 hinv94 h64 as ⟨v145, s95, hinv95, h_v145⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 h_v144 dropping hinv94 s94
    step as ⟨e_v146, he_v146⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v146 (by rw [he_v146]; rfl) h_v145 h_a0 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v146, s96, hinv96, h_v146⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 h_v144 dropping h_v145 he_v146 hinv95 e_v146 s95 v145
    store_step with ih.eo__24str_5fflatten s96 v146 _ hinv96 h64 (hG.rem hrem) h_v146 as ⟨v147, s97, hinv97, h_v147⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 h_v144 dropping h_v146 hinv96 s96 v146
    step as ⟨e_v148, he_v148⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v148 (by rw [he_v148]; rfl) h_v144 h_v147 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v148, s98, hinv98, h_v148⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 dropping h_v144 h_v147 he_v148 hinv97 e_v148 s97 v144 v147
    store_step with ih.eo__24str_5fre_5fconsume_5frec s98 v137 v143 v148 _ _ _ hinv98 h64 (hG.rem hrem) h_v137 h_v143 h_v148 as ⟨v149, s99, hinv99, h_v149⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v137 h_v143 h_v148 hinv98 s98 v137 v143 v148
    store_step with ih.eo__24str_5fmembership_5fre s99 v149 _ hinv99 h64 (hG.rem hrem) h_v149 as ⟨v150, s100, hinv100, h_v150⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v149 hinv99 s99 v149
    store_step with CtorSpec.eo_str_2eto_5fre.constant s100 hinv100 h64 as ⟨v151, s101, hinv101, h_v151⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v150 dropping hinv100 s100
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s101 _ _ rfl hinv101 h64 as ⟨v152, s102, hinv102, h_v152⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v150 h_v151 dropping hinv101 s101
    store_step with Store.apply_rep s102 v151 v152 _ _ hinv102 h64 h_v151 h_v152 (by ns_tac) (by ns_tac) as ⟨v153, s103, hinv103, h_v153⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v150 dropping h_v151 h_v152 hinv102 s102 v151 v152
    step as ⟨e_v154, he_v154⟩
    store_step with Store.builtin_spec_eq s103 e_v154 (by rw [he_v154]; rfl) h_v150 h_v153 hinv103 h64 as ⟨v154, s104, hinv104, h_v154⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v150 h_v153 he_v154 hinv103 e_v154 s103 v150 v153
    step as ⟨e_v155, he_v155⟩
    store_step with Store.builtin_spec_not s104 e_v155 (by rw [he_v155]; rfl) h_v154 hinv104 h64 as ⟨v155, s105, hinv105, h_v155⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v154 he_v155 hinv104 e_v155 s104 v154
    step as ⟨e_v156, he_v156⟩
    store_step with Store.builtin_spec_and s105 e_v156 (by rw [he_v156]; rfl) h_v132 h_v155 hinv105 h64 as ⟨v156, s106, hinv106, h_v156⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v132 h_v155 he_v156 hinv105 e_v156 s105 v132 v155
    have h_ite_v180 := (show if_5_eo__24str_5fre_5fconsume s106 v156 a0 v2 ⦃ r s' => s'.Inv ∧ s106.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_5_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s106
      rcases Store.boolean_value_term h_v156 with ⟨hx_157, hbv_157⟩ | ⟨hx_157, hbv_157⟩ | ⟨hx_157, hbv_157⟩
      · ite_branch hbv_157
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v157, s107, hinv107, h_v157⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v156 v156
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v158, s108, hinv108, h_v158⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v157 dropping
        step as ⟨e_v159, he_v159⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v159 (by rw [he_v159]; rfl) h_v158 h_a0 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v159, s109, hinv109, h_v159⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v157 dropping h_v158 he_v159 e_v159 v158
        store_step with ih.eo__24str_5fflatten s109 v159 _ hinv109 h64 (hG.rem hrem) h_v159 as ⟨v160, s110, hinv110, h_v160⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v157 dropping h_v159 v159
        step as ⟨e_v161, he_v161⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s110 e_v161 (by rw [he_v161]; rfl) h_v157 h_v160 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v161, s111, hinv111, h_v161⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v157 h_v160 he_v161 e_v161 v157 v160
        ite_done hinv111 hG with (eo_ite_true_rep _ hx_157 h_v161)
      · ite_branch hbv_157
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v162, s107, hinv107, h_v162⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v156 v156
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v163, s108, hinv108, h_v163⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v162 dropping
        step as ⟨e_v164, he_v164⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v164 (by rw [he_v164]; rfl) h_v163 h_a0 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v164, s109, hinv109, h_v164⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v162 dropping h_v163 he_v164 e_v164 v163
        store_step with ih.eo__24str_5fflatten s109 v164 _ hinv109 h64 (hG.rem hrem) h_v164 as ⟨v165, s110, hinv110, h_v165⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v162 dropping h_v164 v164
        step as ⟨e_v166, he_v166⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s110 e_v166 (by rw [he_v166]; rfl) h_v162 h_v165 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v166, s111, hinv111, h_v166⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v162 h_v165 he_v166 e_v166 v162 v165
        store_step with Store.literal_boolean_spec s111 true hinv111 h64 as ⟨v167, s112, hinv112, h_v167⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 dropping
        store_step with ih.eo__24re_5fflatten s112 v167 v2 _ _ hinv112 h64 (hG.rem hrem) h_v167 h_v2 as ⟨v168, s113, hinv113, h_v168⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 dropping h_v167 v167
        store_step with CtorSpec.eo_str_2eto_5fre.constant s113 hinv113 h64 as ⟨v169, s114, hinv114, h_v169⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v168 dropping hinv113 s113
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s114 _ _ rfl hinv114 h64 as ⟨v170, s115, hinv115, h_v170⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v168 h_v169 dropping hinv114 s114
        store_step with Store.apply_rep s115 v169 v170 _ _ hinv115 h64 h_v169 h_v170 (by ns_tac) (by ns_tac) as ⟨v171, s116, hinv116, h_v171⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v168 dropping h_v169 h_v170 hinv115 s115 v169 v170
        store_step with ih.eo__24re_5frev_5fmap_5frev s116 v168 v171 _ _ hinv116 h64 (hG.rem hrem) h_v168 h_v171 as ⟨v172, s117, hinv117, h_v172⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 dropping h_v168 h_v171 hinv116 s116 v168 v171
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v173, s118, hinv118, h_v173⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 dropping hinv117 s117
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v174, s119, hinv119, h_v174⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 h_v173 dropping hinv118 s118
        step as ⟨e_v175, he_v175⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v175 (by rw [he_v175]; rfl) h_v174 h_a0 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v175, s120, hinv120, h_v175⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 h_v173 dropping h_v174 he_v175 hinv119 e_v175 s119 v174
        store_step with ih.eo__24str_5fflatten s120 v175 _ hinv120 h64 (hG.rem hrem) h_v175 as ⟨v176, s121, hinv121, h_v176⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 h_v173 dropping h_v175 hinv120 s120 v175
        step as ⟨e_v177, he_v177⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v177 (by rw [he_v177]; rfl) h_v173 h_v176 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s122, hinv122, h_v177⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 dropping h_v173 h_v176 he_v177 hinv121 e_v177 s121 v173 v176
        store_step with ih.eo__24str_5fre_5fconsume_5frec s122 v166 v172 v177 _ _ _ hinv122 h64 (hG.rem hrem) h_v166 h_v172 h_v177 as ⟨v178, s123, hinv123, h_v178⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v166 h_v172 h_v177 hinv122 s122 v166 v172 v177
        store_step with ih.eo__24str_5fmembership_5fstr s123 v178 _ hinv123 h64 (hG.rem hrem) h_v178 as ⟨v179, s124, hinv124, h_v179⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v178 hinv123 s123 v178
        ite_done hinv124 hG with (eo_ite_false_rep _ hx_157 h_v179)
      · ite_branch hbv_157
        ite_stuck hinv106 hG with hx_157)
    store_step with h_ite_v180 as ⟨v180, s107, hinv107, h_v180⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_ite_v180 h_v156 hinv106 s106 v156
    step as ⟨e_v181, he_v181⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s107 e_v181 (by rw [he_v181]; rfl) h_v131 h_v180 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v181, s108, hinv108, h_v181⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 dropping h_v131 h_v180 he_v181 hinv107 e_v181 s107 v131 v180
    store_step with ih.eo__24str_5fre_5fconsume_5frec s108 v74 v130 v181 _ _ _ hinv108 h64 (hG.rem hrem) h_v74 h_v130 h_v181 as ⟨v182, s109, hinv109, h_v182⟩ growing hG carrying h_a0 h_v2 dropping h_v130 h_v181 h_v74 hinv108 s108 v130 v181 v74
    store_step with Store.literal_boolean_spec s109 false hinv109 h64 as ⟨v183, s110, hinv110, h_v183⟩ growing hG carrying h_a0 h_v2 h_v182 dropping hinv109 s109
    step as ⟨e_v184, he_v184⟩
    store_step with Store.builtin_spec_eq s110 e_v184 (by rw [he_v184]; rfl) h_v182 h_v183 hinv110 h64 as ⟨v184, s111, hinv111, h_v184⟩ growing hG carrying h_a0 h_v2 dropping h_v182 h_v183 he_v184 hinv110 e_v184 s110 v182 v183
    have h_ite_v516 := case_0_eo__24str_5fre_5fconsume_ite_v516 n ih s111 v184 a0 v2 hinv111 h64 (hG.rem hrem) h_v184 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v516 as ⟨v516, s112, hinv112, h_v516⟩ growing hG carrying dropping h_a0 h_ite_v516 h_v184 h_v2 hinv111 s111 v184 v2
    ite_done hinv112 hG with (eo_ite_false_rep _ hx_23 h_v516)
  · ite_branch hbv_23
    ite_stuck hinv20 hG with hx_23

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v642 (n : Nat) (ih : Specs n) (s96 : Store) (v617 v2 a0 : Term) {x_v617 x_v2 x_a0 : Eo.Term}
    (hinv96 : s96.Inv) (h64 : Platform64) (hrem : s96.remaining ≤ n) (h_v617 : Represents.rep s96 v617 x_v617) (h_v2 : Represents.rep s96 v2 x_v2) (h_a0 : Represents.rep s96 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_45_eo__24str_5fre_5fconsume s96 v617 v2 a0 ⦃ r s' => s'.Inv ∧ s96.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v617 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_45_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s96
  rcases Store.boolean_value_term h_v617 with ⟨hx_618, hbv_618⟩ | ⟨hx_618, hbv_618⟩ | ⟨hx_618, hbv_618⟩
  · ite_branch hbv_618
    store_step with Store.literal_boolean_spec s96 true hinv96 h64 as ⟨v618, s97, hinv97, h_v618⟩ growing hG carrying h_a0 h_v2 dropping h_v617
    store_step with ih.eo__24re_5fflatten s97 v618 v2 _ _ hinv97 h64 (hG.rem hrem) h_v618 h_v2 as ⟨v619, s98, hinv98, h_v619⟩ growing hG carrying h_a0 h_v2 dropping h_v618 v618
    store_step with CtorSpec.eo_str_2eto_5fre.constant s98 hinv98 h64 as ⟨v620, s99, hinv99, h_v620⟩ growing hG carrying h_a0 h_v2 h_v619 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s99 _ _ rfl hinv99 h64 as ⟨v621, s100, hinv100, h_v621⟩ growing hG carrying h_a0 h_v2 h_v619 h_v620 dropping
    store_step with Store.apply_rep s100 v620 v621 _ _ hinv100 h64 h_v620 h_v621 (by ns_tac) (by ns_tac) as ⟨v622, s101, hinv101, h_v622⟩ growing hG carrying h_a0 h_v2 h_v619 dropping h_v620 h_v621 v620 v621
    store_step with ih.eo__24re_5frev_5fmap_5frev s101 v619 v622 _ _ hinv101 h64 (hG.rem hrem) h_v619 h_v622 as ⟨v623, s102, hinv102, h_v623⟩ growing hG carrying h_a0 h_v2 dropping h_v619 h_v622 v619 v622
    ite_done hinv102 hG with (eo_ite_true_rep _ hx_618 h_v623)
  · ite_branch hbv_618
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s96 hinv96 h64 as ⟨v624, s97, hinv97, h_v624⟩ growing hG carrying h_a0 h_v2 dropping h_v617
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v625, s98, hinv98, h_v625⟩ growing hG carrying h_a0 h_v2 h_v624 dropping hinv97 s97
    step as ⟨e_v626, he_v626⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s98 e_v626 (by rw [he_v626]; rfl) h_v625 h_a0 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v626, s99, hinv99, h_v626⟩ growing hG carrying h_a0 h_v2 h_v624 dropping h_v625 he_v626 hinv98 e_v626 s98 v625
    store_step with ih.eo__24str_5fflatten s99 v626 _ hinv99 h64 (hG.rem hrem) h_v626 as ⟨v627, s100, hinv100, h_v627⟩ growing hG carrying h_a0 h_v2 h_v624 dropping h_v626 hinv99 s99 v626
    step as ⟨e_v628, he_v628⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s100 e_v628 (by rw [he_v628]; rfl) h_v624 h_v627 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v628, s101, hinv101, h_v628⟩ growing hG carrying h_a0 h_v2 dropping h_v624 h_v627 he_v628 hinv100 e_v628 s100 v624 v627
    store_step with Store.literal_boolean_spec s101 true hinv101 h64 as ⟨v629, s102, hinv102, h_v629⟩ growing hG carrying h_a0 h_v2 h_v628 dropping hinv101 s101
    store_step with ih.eo__24re_5fflatten s102 v629 v2 _ _ hinv102 h64 (hG.rem hrem) h_v629 h_v2 as ⟨v630, s103, hinv103, h_v630⟩ growing hG carrying h_a0 h_v628 dropping h_v2 h_v629 hinv102 s102 v2 v629
    store_step with CtorSpec.eo_str_2eto_5fre.constant s103 hinv103 h64 as ⟨v631, s104, hinv104, h_v631⟩ growing hG carrying h_a0 h_v628 h_v630 dropping hinv103 s103
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s104 _ _ rfl hinv104 h64 as ⟨v632, s105, hinv105, h_v632⟩ growing hG carrying h_a0 h_v628 h_v630 h_v631 dropping hinv104 s104
    store_step with Store.apply_rep s105 v631 v632 _ _ hinv105 h64 h_v631 h_v632 (by ns_tac) (by ns_tac) as ⟨v633, s106, hinv106, h_v633⟩ growing hG carrying h_a0 h_v628 h_v630 dropping h_v631 h_v632 hinv105 s105 v631 v632
    store_step with ih.eo__24re_5frev_5fmap_5frev s106 v630 v633 _ _ hinv106 h64 (hG.rem hrem) h_v630 h_v633 as ⟨v634, s107, hinv107, h_v634⟩ growing hG carrying h_a0 h_v628 dropping h_v630 h_v633 hinv106 s106 v630 v633
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s107 hinv107 h64 as ⟨v635, s108, hinv108, h_v635⟩ growing hG carrying h_a0 h_v628 h_v634 dropping hinv107 s107
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v636, s109, hinv109, h_v636⟩ growing hG carrying h_a0 h_v628 h_v634 h_v635 dropping hinv108 s108
    step as ⟨e_v637, he_v637⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s109 e_v637 (by rw [he_v637]; rfl) h_v636 h_a0 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v637, s110, hinv110, h_v637⟩ growing hG carrying h_v628 h_v634 h_v635 dropping h_a0 h_v636 he_v637 hinv109 e_v637 s109 v636
    store_step with ih.eo__24str_5fflatten s110 v637 _ hinv110 h64 (hG.rem hrem) h_v637 as ⟨v638, s111, hinv111, h_v638⟩ growing hG carrying h_v628 h_v634 h_v635 dropping h_v637 hinv110 s110 v637
    step as ⟨e_v639, he_v639⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s111 e_v639 (by rw [he_v639]; rfl) h_v635 h_v638 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v639, s112, hinv112, h_v639⟩ growing hG carrying h_v628 h_v634 dropping h_v635 h_v638 he_v639 hinv111 e_v639 s111 v635 v638
    store_step with ih.eo__24str_5fre_5fconsume_5frec s112 v628 v634 v639 _ _ _ hinv112 h64 (hG.rem hrem) h_v628 h_v634 h_v639 as ⟨v640, s113, hinv113, h_v640⟩ growing hG carrying dropping h_v628 h_v634 h_v639 hinv112 s112 v628 v634 v639
    store_step with ih.eo__24str_5fmembership_5fre s113 v640 _ hinv113 h64 (hG.rem hrem) h_v640 as ⟨v641, s114, hinv114, h_v641⟩ growing hG carrying dropping h_v640 hinv113 s113 v640
    ite_done hinv114 hG with (eo_ite_false_rep _ hx_618 h_v641)
  · ite_branch hbv_618
    ite_stuck hinv96 hG with hx_618

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v754 (n : Nat) (ih : Specs n) (s161 : Store) (v730 a0 v2 : Term) {x_v730 x_a0 x_v2 : Eo.Term}
    (hinv161 : s161.Inv) (h64 : Platform64) (hrem : s161.remaining ≤ n) (h_v730 : Represents.rep s161 v730 x_v730) (h_a0 : Represents.rep s161 a0 x_a0) (h_v2 : Represents.rep s161 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_49_eo__24str_5fre_5fconsume s161 v730 a0 v2 ⦃ r s' => s'.Inv ∧ s161.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v730 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_49_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s161
  rcases Store.boolean_value_term h_v730 with ⟨hx_731, hbv_731⟩ | ⟨hx_731, hbv_731⟩ | ⟨hx_731, hbv_731⟩
  · ite_branch hbv_731
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s161 hinv161 h64 as ⟨v731, s162, hinv162, h_v731⟩ growing hG carrying h_a0 h_v2 dropping h_v730
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s162 hinv162 h64 as ⟨v732, s163, hinv163, h_v732⟩ growing hG carrying h_a0 h_v2 h_v731 dropping
    step as ⟨e_v733, he_v733⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s163 e_v733 (by rw [he_v733]; rfl) h_v732 h_a0 hinv163 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v733, s164, hinv164, h_v733⟩ growing hG carrying h_a0 h_v2 h_v731 dropping h_v732 he_v733 e_v733 v732
    store_step with ih.eo__24str_5fflatten s164 v733 _ hinv164 h64 (hG.rem hrem) h_v733 as ⟨v734, s165, hinv165, h_v734⟩ growing hG carrying h_a0 h_v2 h_v731 dropping h_v733 v733
    step as ⟨e_v735, he_v735⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s165 e_v735 (by rw [he_v735]; rfl) h_v731 h_v734 hinv165 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v735, s166, hinv166, h_v735⟩ growing hG carrying h_a0 h_v2 dropping h_v731 h_v734 he_v735 e_v735 v731 v734
    ite_done hinv166 hG with (eo_ite_true_rep _ hx_731 h_v735)
  · ite_branch hbv_731
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s161 hinv161 h64 as ⟨v736, s162, hinv162, h_v736⟩ growing hG carrying h_a0 h_v2 dropping h_v730
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s162 hinv162 h64 as ⟨v737, s163, hinv163, h_v737⟩ growing hG carrying h_a0 h_v2 h_v736 dropping hinv162 s162
    step as ⟨e_v738, he_v738⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s163 e_v738 (by rw [he_v738]; rfl) h_v737 h_a0 hinv163 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v738, s164, hinv164, h_v738⟩ growing hG carrying h_a0 h_v2 h_v736 dropping h_v737 he_v738 hinv163 e_v738 s163 v737
    store_step with ih.eo__24str_5fflatten s164 v738 _ hinv164 h64 (hG.rem hrem) h_v738 as ⟨v739, s165, hinv165, h_v739⟩ growing hG carrying h_a0 h_v2 h_v736 dropping h_v738 hinv164 s164 v738
    step as ⟨e_v740, he_v740⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s165 e_v740 (by rw [he_v740]; rfl) h_v736 h_v739 hinv165 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v740, s166, hinv166, h_v740⟩ growing hG carrying h_a0 h_v2 dropping h_v736 h_v739 he_v740 hinv165 e_v740 s165 v736 v739
    store_step with Store.literal_boolean_spec s166 true hinv166 h64 as ⟨v741, s167, hinv167, h_v741⟩ growing hG carrying h_a0 h_v2 h_v740 dropping hinv166 s166
    store_step with ih.eo__24re_5fflatten s167 v741 v2 _ _ hinv167 h64 (hG.rem hrem) h_v741 h_v2 as ⟨v742, s168, hinv168, h_v742⟩ growing hG carrying h_a0 h_v740 dropping h_v2 h_v741 hinv167 s167 v2 v741
    store_step with CtorSpec.eo_str_2eto_5fre.constant s168 hinv168 h64 as ⟨v743, s169, hinv169, h_v743⟩ growing hG carrying h_a0 h_v740 h_v742 dropping hinv168 s168
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s169 _ _ rfl hinv169 h64 as ⟨v744, s170, hinv170, h_v744⟩ growing hG carrying h_a0 h_v740 h_v742 h_v743 dropping hinv169 s169
    store_step with Store.apply_rep s170 v743 v744 _ _ hinv170 h64 h_v743 h_v744 (by ns_tac) (by ns_tac) as ⟨v745, s171, hinv171, h_v745⟩ growing hG carrying h_a0 h_v740 h_v742 dropping h_v743 h_v744 hinv170 s170 v743 v744
    store_step with ih.eo__24re_5frev_5fmap_5frev s171 v742 v745 _ _ hinv171 h64 (hG.rem hrem) h_v742 h_v745 as ⟨v746, s172, hinv172, h_v746⟩ growing hG carrying h_a0 h_v740 dropping h_v742 h_v745 hinv171 s171 v742 v745
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s172 hinv172 h64 as ⟨v747, s173, hinv173, h_v747⟩ growing hG carrying h_a0 h_v740 h_v746 dropping hinv172 s172
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s173 hinv173 h64 as ⟨v748, s174, hinv174, h_v748⟩ growing hG carrying h_a0 h_v740 h_v746 h_v747 dropping hinv173 s173
    step as ⟨e_v749, he_v749⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s174 e_v749 (by rw [he_v749]; rfl) h_v748 h_a0 hinv174 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v749, s175, hinv175, h_v749⟩ growing hG carrying h_v740 h_v746 h_v747 dropping h_a0 h_v748 he_v749 hinv174 e_v749 s174 v748
    store_step with ih.eo__24str_5fflatten s175 v749 _ hinv175 h64 (hG.rem hrem) h_v749 as ⟨v750, s176, hinv176, h_v750⟩ growing hG carrying h_v740 h_v746 h_v747 dropping h_v749 hinv175 s175 v749
    step as ⟨e_v751, he_v751⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s176 e_v751 (by rw [he_v751]; rfl) h_v747 h_v750 hinv176 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v751, s177, hinv177, h_v751⟩ growing hG carrying h_v740 h_v746 dropping h_v747 h_v750 he_v751 hinv176 e_v751 s176 v747 v750
    store_step with ih.eo__24str_5fre_5fconsume_5frec s177 v740 v746 v751 _ _ _ hinv177 h64 (hG.rem hrem) h_v740 h_v746 h_v751 as ⟨v752, s178, hinv178, h_v752⟩ growing hG carrying dropping h_v740 h_v746 h_v751 hinv177 s177 v740 v746 v751
    store_step with ih.eo__24str_5fmembership_5fstr s178 v752 _ hinv178 h64 (hG.rem hrem) h_v752 as ⟨v753, s179, hinv179, h_v753⟩ growing hG carrying dropping h_v752 hinv178 s178 v752
    ite_done hinv179 hG with (eo_ite_false_rep _ hx_731 h_v753)
  · ite_branch hbv_731
    ite_stuck hinv161 hG with hx_731

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v806 (n : Nat) (ih : Specs n) (s189 : Store) (v781 v2 a0 : Term) {x_v781 x_v2 x_a0 : Eo.Term}
    (hinv189 : s189.Inv) (h64 : Platform64) (hrem : s189.remaining ≤ n) (h_v781 : Represents.rep s189 v781 x_v781) (h_v2 : Represents.rep s189 v2 x_v2) (h_a0 : Represents.rep s189 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_51_eo__24str_5fre_5fconsume s189 v781 v2 a0 ⦃ r s' => s'.Inv ∧ s189.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v781 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_51_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s189
  rcases Store.boolean_value_term h_v781 with ⟨hx_782, hbv_782⟩ | ⟨hx_782, hbv_782⟩ | ⟨hx_782, hbv_782⟩
  · ite_branch hbv_782
    store_step with Store.literal_boolean_spec s189 true hinv189 h64 as ⟨v782, s190, hinv190, h_v782⟩ growing hG carrying h_a0 h_v2 dropping h_v781
    store_step with ih.eo__24re_5fflatten s190 v782 v2 _ _ hinv190 h64 (hG.rem hrem) h_v782 h_v2 as ⟨v783, s191, hinv191, h_v783⟩ growing hG carrying h_a0 h_v2 dropping h_v782 v782
    store_step with CtorSpec.eo_str_2eto_5fre.constant s191 hinv191 h64 as ⟨v784, s192, hinv192, h_v784⟩ growing hG carrying h_a0 h_v2 h_v783 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s192 _ _ rfl hinv192 h64 as ⟨v785, s193, hinv193, h_v785⟩ growing hG carrying h_a0 h_v2 h_v783 h_v784 dropping
    store_step with Store.apply_rep s193 v784 v785 _ _ hinv193 h64 h_v784 h_v785 (by ns_tac) (by ns_tac) as ⟨v786, s194, hinv194, h_v786⟩ growing hG carrying h_a0 h_v2 h_v783 dropping h_v784 h_v785 v784 v785
    store_step with ih.eo__24re_5frev_5fmap_5frev s194 v783 v786 _ _ hinv194 h64 (hG.rem hrem) h_v783 h_v786 as ⟨v787, s195, hinv195, h_v787⟩ growing hG carrying h_a0 h_v2 dropping h_v783 h_v786 v783 v786
    ite_done hinv195 hG with (eo_ite_true_rep _ hx_782 h_v787)
  · ite_branch hbv_782
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s189 hinv189 h64 as ⟨v788, s190, hinv190, h_v788⟩ growing hG carrying h_a0 h_v2 dropping h_v781
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s190 hinv190 h64 as ⟨v789, s191, hinv191, h_v789⟩ growing hG carrying h_a0 h_v2 h_v788 dropping hinv190 s190
    step as ⟨e_v790, he_v790⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s191 e_v790 (by rw [he_v790]; rfl) h_v789 h_a0 hinv191 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v790, s192, hinv192, h_v790⟩ growing hG carrying h_a0 h_v2 h_v788 dropping h_v789 he_v790 hinv191 e_v790 s191 v789
    store_step with ih.eo__24str_5fflatten s192 v790 _ hinv192 h64 (hG.rem hrem) h_v790 as ⟨v791, s193, hinv193, h_v791⟩ growing hG carrying h_a0 h_v2 h_v788 dropping h_v790 hinv192 s192 v790
    step as ⟨e_v792, he_v792⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s193 e_v792 (by rw [he_v792]; rfl) h_v788 h_v791 hinv193 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v792, s194, hinv194, h_v792⟩ growing hG carrying h_a0 h_v2 dropping h_v788 h_v791 he_v792 hinv193 e_v792 s193 v788 v791
    store_step with Store.literal_boolean_spec s194 true hinv194 h64 as ⟨v793, s195, hinv195, h_v793⟩ growing hG carrying h_a0 h_v2 h_v792 dropping hinv194 s194
    store_step with ih.eo__24re_5fflatten s195 v793 v2 _ _ hinv195 h64 (hG.rem hrem) h_v793 h_v2 as ⟨v794, s196, hinv196, h_v794⟩ growing hG carrying h_a0 h_v792 dropping h_v2 h_v793 hinv195 s195 v2 v793
    store_step with CtorSpec.eo_str_2eto_5fre.constant s196 hinv196 h64 as ⟨v795, s197, hinv197, h_v795⟩ growing hG carrying h_a0 h_v792 h_v794 dropping hinv196 s196
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s197 _ _ rfl hinv197 h64 as ⟨v796, s198, hinv198, h_v796⟩ growing hG carrying h_a0 h_v792 h_v794 h_v795 dropping hinv197 s197
    store_step with Store.apply_rep s198 v795 v796 _ _ hinv198 h64 h_v795 h_v796 (by ns_tac) (by ns_tac) as ⟨v797, s199, hinv199, h_v797⟩ growing hG carrying h_a0 h_v792 h_v794 dropping h_v795 h_v796 hinv198 s198 v795 v796
    store_step with ih.eo__24re_5frev_5fmap_5frev s199 v794 v797 _ _ hinv199 h64 (hG.rem hrem) h_v794 h_v797 as ⟨v798, s200, hinv200, h_v798⟩ growing hG carrying h_a0 h_v792 dropping h_v794 h_v797 hinv199 s199 v794 v797
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s200 hinv200 h64 as ⟨v799, s201, hinv201, h_v799⟩ growing hG carrying h_a0 h_v792 h_v798 dropping hinv200 s200
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s201 hinv201 h64 as ⟨v800, s202, hinv202, h_v800⟩ growing hG carrying h_a0 h_v792 h_v798 h_v799 dropping hinv201 s201
    step as ⟨e_v801, he_v801⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s202 e_v801 (by rw [he_v801]; rfl) h_v800 h_a0 hinv202 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v801, s203, hinv203, h_v801⟩ growing hG carrying h_v792 h_v798 h_v799 dropping h_a0 h_v800 he_v801 hinv202 e_v801 s202 v800
    store_step with ih.eo__24str_5fflatten s203 v801 _ hinv203 h64 (hG.rem hrem) h_v801 as ⟨v802, s204, hinv204, h_v802⟩ growing hG carrying h_v792 h_v798 h_v799 dropping h_v801 hinv203 s203 v801
    step as ⟨e_v803, he_v803⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s204 e_v803 (by rw [he_v803]; rfl) h_v799 h_v802 hinv204 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v803, s205, hinv205, h_v803⟩ growing hG carrying h_v792 h_v798 dropping h_v799 h_v802 he_v803 hinv204 e_v803 s204 v799 v802
    store_step with ih.eo__24str_5fre_5fconsume_5frec s205 v792 v798 v803 _ _ _ hinv205 h64 (hG.rem hrem) h_v792 h_v798 h_v803 as ⟨v804, s206, hinv206, h_v804⟩ growing hG carrying dropping h_v792 h_v798 h_v803 hinv205 s205 v792 v798 v803
    store_step with ih.eo__24str_5fmembership_5fre s206 v804 _ hinv206 h64 (hG.rem hrem) h_v804 as ⟨v805, s207, hinv207, h_v805⟩ growing hG carrying dropping h_v804 hinv206 s206 v804
    ite_done hinv207 hG with (eo_ite_false_rep _ hx_782 h_v805)
  · ite_branch hbv_782
    ite_stuck hinv189 hG with hx_782

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v861 (n : Nat) (ih : Specs n) (s221 : Store) (v837 a0 v2 : Term) {x_v837 x_a0 x_v2 : Eo.Term}
    (hinv221 : s221.Inv) (h64 : Platform64) (hrem : s221.remaining ≤ n) (h_v837 : Represents.rep s221 v837 x_v837) (h_a0 : Represents.rep s221 a0 x_a0) (h_v2 : Represents.rep s221 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_53_eo__24str_5fre_5fconsume s221 v837 a0 v2 ⦃ r s' => s'.Inv ∧ s221.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v837 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_53_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s221
  rcases Store.boolean_value_term h_v837 with ⟨hx_838, hbv_838⟩ | ⟨hx_838, hbv_838⟩ | ⟨hx_838, hbv_838⟩
  · ite_branch hbv_838
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s221 hinv221 h64 as ⟨v838, s222, hinv222, h_v838⟩ growing hG carrying h_a0 h_v2 dropping h_v837
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s222 hinv222 h64 as ⟨v839, s223, hinv223, h_v839⟩ growing hG carrying h_a0 h_v2 h_v838 dropping
    step as ⟨e_v840, he_v840⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s223 e_v840 (by rw [he_v840]; rfl) h_v839 h_a0 hinv223 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v840, s224, hinv224, h_v840⟩ growing hG carrying h_a0 h_v2 h_v838 dropping h_v839 he_v840 e_v840 v839
    store_step with ih.eo__24str_5fflatten s224 v840 _ hinv224 h64 (hG.rem hrem) h_v840 as ⟨v841, s225, hinv225, h_v841⟩ growing hG carrying h_a0 h_v2 h_v838 dropping h_v840 v840
    step as ⟨e_v842, he_v842⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s225 e_v842 (by rw [he_v842]; rfl) h_v838 h_v841 hinv225 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v842, s226, hinv226, h_v842⟩ growing hG carrying h_a0 h_v2 dropping h_v838 h_v841 he_v842 e_v842 v838 v841
    ite_done hinv226 hG with (eo_ite_true_rep _ hx_838 h_v842)
  · ite_branch hbv_838
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s221 hinv221 h64 as ⟨v843, s222, hinv222, h_v843⟩ growing hG carrying h_a0 h_v2 dropping h_v837
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s222 hinv222 h64 as ⟨v844, s223, hinv223, h_v844⟩ growing hG carrying h_a0 h_v2 h_v843 dropping hinv222 s222
    step as ⟨e_v845, he_v845⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s223 e_v845 (by rw [he_v845]; rfl) h_v844 h_a0 hinv223 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v845, s224, hinv224, h_v845⟩ growing hG carrying h_a0 h_v2 h_v843 dropping h_v844 he_v845 hinv223 e_v845 s223 v844
    store_step with ih.eo__24str_5fflatten s224 v845 _ hinv224 h64 (hG.rem hrem) h_v845 as ⟨v846, s225, hinv225, h_v846⟩ growing hG carrying h_a0 h_v2 h_v843 dropping h_v845 hinv224 s224 v845
    step as ⟨e_v847, he_v847⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s225 e_v847 (by rw [he_v847]; rfl) h_v843 h_v846 hinv225 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v847, s226, hinv226, h_v847⟩ growing hG carrying h_a0 h_v2 dropping h_v843 h_v846 he_v847 hinv225 e_v847 s225 v843 v846
    store_step with Store.literal_boolean_spec s226 true hinv226 h64 as ⟨v848, s227, hinv227, h_v848⟩ growing hG carrying h_a0 h_v2 h_v847 dropping hinv226 s226
    store_step with ih.eo__24re_5fflatten s227 v848 v2 _ _ hinv227 h64 (hG.rem hrem) h_v848 h_v2 as ⟨v849, s228, hinv228, h_v849⟩ growing hG carrying h_a0 h_v847 dropping h_v2 h_v848 hinv227 s227 v2 v848
    store_step with CtorSpec.eo_str_2eto_5fre.constant s228 hinv228 h64 as ⟨v850, s229, hinv229, h_v850⟩ growing hG carrying h_a0 h_v847 h_v849 dropping hinv228 s228
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s229 _ _ rfl hinv229 h64 as ⟨v851, s230, hinv230, h_v851⟩ growing hG carrying h_a0 h_v847 h_v849 h_v850 dropping hinv229 s229
    store_step with Store.apply_rep s230 v850 v851 _ _ hinv230 h64 h_v850 h_v851 (by ns_tac) (by ns_tac) as ⟨v852, s231, hinv231, h_v852⟩ growing hG carrying h_a0 h_v847 h_v849 dropping h_v850 h_v851 hinv230 s230 v850 v851
    store_step with ih.eo__24re_5frev_5fmap_5frev s231 v849 v852 _ _ hinv231 h64 (hG.rem hrem) h_v849 h_v852 as ⟨v853, s232, hinv232, h_v853⟩ growing hG carrying h_a0 h_v847 dropping h_v849 h_v852 hinv231 s231 v849 v852
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s232 hinv232 h64 as ⟨v854, s233, hinv233, h_v854⟩ growing hG carrying h_a0 h_v847 h_v853 dropping hinv232 s232
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s233 hinv233 h64 as ⟨v855, s234, hinv234, h_v855⟩ growing hG carrying h_a0 h_v847 h_v853 h_v854 dropping hinv233 s233
    step as ⟨e_v856, he_v856⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s234 e_v856 (by rw [he_v856]; rfl) h_v855 h_a0 hinv234 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v856, s235, hinv235, h_v856⟩ growing hG carrying h_v847 h_v853 h_v854 dropping h_a0 h_v855 he_v856 hinv234 e_v856 s234 v855
    store_step with ih.eo__24str_5fflatten s235 v856 _ hinv235 h64 (hG.rem hrem) h_v856 as ⟨v857, s236, hinv236, h_v857⟩ growing hG carrying h_v847 h_v853 h_v854 dropping h_v856 hinv235 s235 v856
    step as ⟨e_v858, he_v858⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s236 e_v858 (by rw [he_v858]; rfl) h_v854 h_v857 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v858, s237, hinv237, h_v858⟩ growing hG carrying h_v847 h_v853 dropping h_v854 h_v857 he_v858 hinv236 e_v858 s236 v854 v857
    store_step with ih.eo__24str_5fre_5fconsume_5frec s237 v847 v853 v858 _ _ _ hinv237 h64 (hG.rem hrem) h_v847 h_v853 h_v858 as ⟨v859, s238, hinv238, h_v859⟩ growing hG carrying dropping h_v847 h_v853 h_v858 hinv237 s237 v847 v853 v858
    store_step with ih.eo__24str_5fmembership_5fstr s238 v859 _ hinv238 h64 (hG.rem hrem) h_v859 as ⟨v860, s239, hinv239, h_v860⟩ growing hG carrying dropping h_v859 hinv238 s238 v859
    ite_done hinv239 hG with (eo_ite_false_rep _ hx_838 h_v860)
  · ite_branch hbv_838
    ite_stuck hinv221 hG with hx_838

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v919 (n : Nat) (ih : Specs n) (s256 : Store) (v895 a0 v2 : Term) {x_v895 x_a0 x_v2 : Eo.Term}
    (hinv256 : s256.Inv) (h64 : Platform64) (hrem : s256.remaining ≤ n) (h_v895 : Represents.rep s256 v895 x_v895) (h_a0 : Represents.rep s256 a0 x_a0) (h_v2 : Represents.rep s256 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_55_eo__24str_5fre_5fconsume s256 v895 a0 v2 ⦃ r s' => s'.Inv ∧ s256.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v895 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_55_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s256
  rcases Store.boolean_value_term h_v895 with ⟨hx_896, hbv_896⟩ | ⟨hx_896, hbv_896⟩ | ⟨hx_896, hbv_896⟩
  · ite_branch hbv_896
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s256 hinv256 h64 as ⟨v896, s257, hinv257, h_v896⟩ growing hG carrying h_a0 h_v2 dropping h_v895
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s257 hinv257 h64 as ⟨v897, s258, hinv258, h_v897⟩ growing hG carrying h_a0 h_v2 h_v896 dropping
    step as ⟨e_v898, he_v898⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s258 e_v898 (by rw [he_v898]; rfl) h_v897 h_a0 hinv258 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v898, s259, hinv259, h_v898⟩ growing hG carrying h_a0 h_v2 h_v896 dropping h_v897 he_v898 e_v898 v897
    store_step with ih.eo__24str_5fflatten s259 v898 _ hinv259 h64 (hG.rem hrem) h_v898 as ⟨v899, s260, hinv260, h_v899⟩ growing hG carrying h_a0 h_v2 h_v896 dropping h_v898 v898
    step as ⟨e_v900, he_v900⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s260 e_v900 (by rw [he_v900]; rfl) h_v896 h_v899 hinv260 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v900, s261, hinv261, h_v900⟩ growing hG carrying h_a0 h_v2 dropping h_v896 h_v899 he_v900 e_v900 v896 v899
    ite_done hinv261 hG with (eo_ite_true_rep _ hx_896 h_v900)
  · ite_branch hbv_896
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s256 hinv256 h64 as ⟨v901, s257, hinv257, h_v901⟩ growing hG carrying h_a0 h_v2 dropping h_v895
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s257 hinv257 h64 as ⟨v902, s258, hinv258, h_v902⟩ growing hG carrying h_a0 h_v2 h_v901 dropping hinv257 s257
    step as ⟨e_v903, he_v903⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s258 e_v903 (by rw [he_v903]; rfl) h_v902 h_a0 hinv258 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v903, s259, hinv259, h_v903⟩ growing hG carrying h_a0 h_v2 h_v901 dropping h_v902 he_v903 hinv258 e_v903 s258 v902
    store_step with ih.eo__24str_5fflatten s259 v903 _ hinv259 h64 (hG.rem hrem) h_v903 as ⟨v904, s260, hinv260, h_v904⟩ growing hG carrying h_a0 h_v2 h_v901 dropping h_v903 hinv259 s259 v903
    step as ⟨e_v905, he_v905⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s260 e_v905 (by rw [he_v905]; rfl) h_v901 h_v904 hinv260 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v905, s261, hinv261, h_v905⟩ growing hG carrying h_a0 h_v2 dropping h_v901 h_v904 he_v905 hinv260 e_v905 s260 v901 v904
    store_step with Store.literal_boolean_spec s261 true hinv261 h64 as ⟨v906, s262, hinv262, h_v906⟩ growing hG carrying h_a0 h_v2 h_v905 dropping hinv261 s261
    store_step with ih.eo__24re_5fflatten s262 v906 v2 _ _ hinv262 h64 (hG.rem hrem) h_v906 h_v2 as ⟨v907, s263, hinv263, h_v907⟩ growing hG carrying h_a0 h_v905 dropping h_v2 h_v906 hinv262 s262 v2 v906
    store_step with CtorSpec.eo_str_2eto_5fre.constant s263 hinv263 h64 as ⟨v908, s264, hinv264, h_v908⟩ growing hG carrying h_a0 h_v905 h_v907 dropping hinv263 s263
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s264 _ _ rfl hinv264 h64 as ⟨v909, s265, hinv265, h_v909⟩ growing hG carrying h_a0 h_v905 h_v907 h_v908 dropping hinv264 s264
    store_step with Store.apply_rep s265 v908 v909 _ _ hinv265 h64 h_v908 h_v909 (by ns_tac) (by ns_tac) as ⟨v910, s266, hinv266, h_v910⟩ growing hG carrying h_a0 h_v905 h_v907 dropping h_v908 h_v909 hinv265 s265 v908 v909
    store_step with ih.eo__24re_5frev_5fmap_5frev s266 v907 v910 _ _ hinv266 h64 (hG.rem hrem) h_v907 h_v910 as ⟨v911, s267, hinv267, h_v911⟩ growing hG carrying h_a0 h_v905 dropping h_v907 h_v910 hinv266 s266 v907 v910
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s267 hinv267 h64 as ⟨v912, s268, hinv268, h_v912⟩ growing hG carrying h_a0 h_v905 h_v911 dropping hinv267 s267
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s268 hinv268 h64 as ⟨v913, s269, hinv269, h_v913⟩ growing hG carrying h_a0 h_v905 h_v911 h_v912 dropping hinv268 s268
    step as ⟨e_v914, he_v914⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s269 e_v914 (by rw [he_v914]; rfl) h_v913 h_a0 hinv269 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v914, s270, hinv270, h_v914⟩ growing hG carrying h_v905 h_v911 h_v912 dropping h_a0 h_v913 he_v914 hinv269 e_v914 s269 v913
    store_step with ih.eo__24str_5fflatten s270 v914 _ hinv270 h64 (hG.rem hrem) h_v914 as ⟨v915, s271, hinv271, h_v915⟩ growing hG carrying h_v905 h_v911 h_v912 dropping h_v914 hinv270 s270 v914
    step as ⟨e_v916, he_v916⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s271 e_v916 (by rw [he_v916]; rfl) h_v912 h_v915 hinv271 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v916, s272, hinv272, h_v916⟩ growing hG carrying h_v905 h_v911 dropping h_v912 h_v915 he_v916 hinv271 e_v916 s271 v912 v915
    store_step with ih.eo__24str_5fre_5fconsume_5frec s272 v905 v911 v916 _ _ _ hinv272 h64 (hG.rem hrem) h_v905 h_v911 h_v916 as ⟨v917, s273, hinv273, h_v917⟩ growing hG carrying dropping h_v905 h_v911 h_v916 hinv272 s272 v905 v911 v916
    store_step with ih.eo__24str_5fmembership_5fstr s273 v917 _ hinv273 h64 (hG.rem hrem) h_v917 as ⟨v918, s274, hinv274, h_v918⟩ growing hG carrying dropping h_v917 hinv273 s273 v917
    ite_done hinv274 hG with (eo_ite_false_rep _ hx_896 h_v918)
  · ite_branch hbv_896
    ite_stuck hinv256 hG with hx_896

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v971 (n : Nat) (ih : Specs n) (s284 : Store) (v946 v2 a0 : Term) {x_v946 x_v2 x_a0 : Eo.Term}
    (hinv284 : s284.Inv) (h64 : Platform64) (hrem : s284.remaining ≤ n) (h_v946 : Represents.rep s284 v946 x_v946) (h_v2 : Represents.rep s284 v2 x_v2) (h_a0 : Represents.rep s284 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_57_eo__24str_5fre_5fconsume s284 v946 v2 a0 ⦃ r s' => s'.Inv ∧ s284.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v946 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_57_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s284
  rcases Store.boolean_value_term h_v946 with ⟨hx_947, hbv_947⟩ | ⟨hx_947, hbv_947⟩ | ⟨hx_947, hbv_947⟩
  · ite_branch hbv_947
    store_step with Store.literal_boolean_spec s284 true hinv284 h64 as ⟨v947, s285, hinv285, h_v947⟩ growing hG carrying h_a0 h_v2 dropping h_v946
    store_step with ih.eo__24re_5fflatten s285 v947 v2 _ _ hinv285 h64 (hG.rem hrem) h_v947 h_v2 as ⟨v948, s286, hinv286, h_v948⟩ growing hG carrying h_a0 h_v2 dropping h_v947 v947
    store_step with CtorSpec.eo_str_2eto_5fre.constant s286 hinv286 h64 as ⟨v949, s287, hinv287, h_v949⟩ growing hG carrying h_a0 h_v2 h_v948 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s287 _ _ rfl hinv287 h64 as ⟨v950, s288, hinv288, h_v950⟩ growing hG carrying h_a0 h_v2 h_v948 h_v949 dropping
    store_step with Store.apply_rep s288 v949 v950 _ _ hinv288 h64 h_v949 h_v950 (by ns_tac) (by ns_tac) as ⟨v951, s289, hinv289, h_v951⟩ growing hG carrying h_a0 h_v2 h_v948 dropping h_v949 h_v950 v949 v950
    store_step with ih.eo__24re_5frev_5fmap_5frev s289 v948 v951 _ _ hinv289 h64 (hG.rem hrem) h_v948 h_v951 as ⟨v952, s290, hinv290, h_v952⟩ growing hG carrying h_a0 h_v2 dropping h_v948 h_v951 v948 v951
    ite_done hinv290 hG with (eo_ite_true_rep _ hx_947 h_v952)
  · ite_branch hbv_947
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s284 hinv284 h64 as ⟨v953, s285, hinv285, h_v953⟩ growing hG carrying h_a0 h_v2 dropping h_v946
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s285 hinv285 h64 as ⟨v954, s286, hinv286, h_v954⟩ growing hG carrying h_a0 h_v2 h_v953 dropping hinv285 s285
    step as ⟨e_v955, he_v955⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s286 e_v955 (by rw [he_v955]; rfl) h_v954 h_a0 hinv286 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v955, s287, hinv287, h_v955⟩ growing hG carrying h_a0 h_v2 h_v953 dropping h_v954 he_v955 hinv286 e_v955 s286 v954
    store_step with ih.eo__24str_5fflatten s287 v955 _ hinv287 h64 (hG.rem hrem) h_v955 as ⟨v956, s288, hinv288, h_v956⟩ growing hG carrying h_a0 h_v2 h_v953 dropping h_v955 hinv287 s287 v955
    step as ⟨e_v957, he_v957⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s288 e_v957 (by rw [he_v957]; rfl) h_v953 h_v956 hinv288 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v957, s289, hinv289, h_v957⟩ growing hG carrying h_a0 h_v2 dropping h_v953 h_v956 he_v957 hinv288 e_v957 s288 v953 v956
    store_step with Store.literal_boolean_spec s289 true hinv289 h64 as ⟨v958, s290, hinv290, h_v958⟩ growing hG carrying h_a0 h_v2 h_v957 dropping hinv289 s289
    store_step with ih.eo__24re_5fflatten s290 v958 v2 _ _ hinv290 h64 (hG.rem hrem) h_v958 h_v2 as ⟨v959, s291, hinv291, h_v959⟩ growing hG carrying h_a0 h_v957 dropping h_v2 h_v958 hinv290 s290 v2 v958
    store_step with CtorSpec.eo_str_2eto_5fre.constant s291 hinv291 h64 as ⟨v960, s292, hinv292, h_v960⟩ growing hG carrying h_a0 h_v957 h_v959 dropping hinv291 s291
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s292 _ _ rfl hinv292 h64 as ⟨v961, s293, hinv293, h_v961⟩ growing hG carrying h_a0 h_v957 h_v959 h_v960 dropping hinv292 s292
    store_step with Store.apply_rep s293 v960 v961 _ _ hinv293 h64 h_v960 h_v961 (by ns_tac) (by ns_tac) as ⟨v962, s294, hinv294, h_v962⟩ growing hG carrying h_a0 h_v957 h_v959 dropping h_v960 h_v961 hinv293 s293 v960 v961
    store_step with ih.eo__24re_5frev_5fmap_5frev s294 v959 v962 _ _ hinv294 h64 (hG.rem hrem) h_v959 h_v962 as ⟨v963, s295, hinv295, h_v963⟩ growing hG carrying h_a0 h_v957 dropping h_v959 h_v962 hinv294 s294 v959 v962
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s295 hinv295 h64 as ⟨v964, s296, hinv296, h_v964⟩ growing hG carrying h_a0 h_v957 h_v963 dropping hinv295 s295
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s296 hinv296 h64 as ⟨v965, s297, hinv297, h_v965⟩ growing hG carrying h_a0 h_v957 h_v963 h_v964 dropping hinv296 s296
    step as ⟨e_v966, he_v966⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s297 e_v966 (by rw [he_v966]; rfl) h_v965 h_a0 hinv297 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v966, s298, hinv298, h_v966⟩ growing hG carrying h_v957 h_v963 h_v964 dropping h_a0 h_v965 he_v966 hinv297 e_v966 s297 v965
    store_step with ih.eo__24str_5fflatten s298 v966 _ hinv298 h64 (hG.rem hrem) h_v966 as ⟨v967, s299, hinv299, h_v967⟩ growing hG carrying h_v957 h_v963 h_v964 dropping h_v966 hinv298 s298 v966
    step as ⟨e_v968, he_v968⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s299 e_v968 (by rw [he_v968]; rfl) h_v964 h_v967 hinv299 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v968, s300, hinv300, h_v968⟩ growing hG carrying h_v957 h_v963 dropping h_v964 h_v967 he_v968 hinv299 e_v968 s299 v964 v967
    store_step with ih.eo__24str_5fre_5fconsume_5frec s300 v957 v963 v968 _ _ _ hinv300 h64 (hG.rem hrem) h_v957 h_v963 h_v968 as ⟨v969, s301, hinv301, h_v969⟩ growing hG carrying dropping h_v957 h_v963 h_v968 hinv300 s300 v957 v963 v968
    store_step with ih.eo__24str_5fmembership_5fre s301 v969 _ hinv301 h64 (hG.rem hrem) h_v969 as ⟨v970, s302, hinv302, h_v970⟩ growing hG carrying dropping h_v969 hinv301 s301 v969
    ite_done hinv302 hG with (eo_ite_false_rep _ hx_947 h_v970)
  · ite_branch hbv_947
    ite_stuck hinv284 hG with hx_947

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1026 (n : Nat) (ih : Specs n) (s316 : Store) (v1002 a0 v2 : Term) {x_v1002 x_a0 x_v2 : Eo.Term}
    (hinv316 : s316.Inv) (h64 : Platform64) (hrem : s316.remaining ≤ n) (h_v1002 : Represents.rep s316 v1002 x_v1002) (h_a0 : Represents.rep s316 a0 x_a0) (h_v2 : Represents.rep s316 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_59_eo__24str_5fre_5fconsume s316 v1002 a0 v2 ⦃ r s' => s'.Inv ∧ s316.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1002 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_59_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s316
  rcases Store.boolean_value_term h_v1002 with ⟨hx_1003, hbv_1003⟩ | ⟨hx_1003, hbv_1003⟩ | ⟨hx_1003, hbv_1003⟩
  · ite_branch hbv_1003
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s316 hinv316 h64 as ⟨v1003, s317, hinv317, h_v1003⟩ growing hG carrying h_a0 h_v2 dropping h_v1002
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s317 hinv317 h64 as ⟨v1004, s318, hinv318, h_v1004⟩ growing hG carrying h_a0 h_v2 h_v1003 dropping
    step as ⟨e_v1005, he_v1005⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s318 e_v1005 (by rw [he_v1005]; rfl) h_v1004 h_a0 hinv318 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1005, s319, hinv319, h_v1005⟩ growing hG carrying h_a0 h_v2 h_v1003 dropping h_v1004 he_v1005 e_v1005 v1004
    store_step with ih.eo__24str_5fflatten s319 v1005 _ hinv319 h64 (hG.rem hrem) h_v1005 as ⟨v1006, s320, hinv320, h_v1006⟩ growing hG carrying h_a0 h_v2 h_v1003 dropping h_v1005 v1005
    step as ⟨e_v1007, he_v1007⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s320 e_v1007 (by rw [he_v1007]; rfl) h_v1003 h_v1006 hinv320 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1007, s321, hinv321, h_v1007⟩ growing hG carrying h_a0 h_v2 dropping h_v1003 h_v1006 he_v1007 e_v1007 v1003 v1006
    ite_done hinv321 hG with (eo_ite_true_rep _ hx_1003 h_v1007)
  · ite_branch hbv_1003
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s316 hinv316 h64 as ⟨v1008, s317, hinv317, h_v1008⟩ growing hG carrying h_a0 h_v2 dropping h_v1002
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s317 hinv317 h64 as ⟨v1009, s318, hinv318, h_v1009⟩ growing hG carrying h_a0 h_v2 h_v1008 dropping hinv317 s317
    step as ⟨e_v1010, he_v1010⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s318 e_v1010 (by rw [he_v1010]; rfl) h_v1009 h_a0 hinv318 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1010, s319, hinv319, h_v1010⟩ growing hG carrying h_a0 h_v2 h_v1008 dropping h_v1009 he_v1010 hinv318 e_v1010 s318 v1009
    store_step with ih.eo__24str_5fflatten s319 v1010 _ hinv319 h64 (hG.rem hrem) h_v1010 as ⟨v1011, s320, hinv320, h_v1011⟩ growing hG carrying h_a0 h_v2 h_v1008 dropping h_v1010 hinv319 s319 v1010
    step as ⟨e_v1012, he_v1012⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s320 e_v1012 (by rw [he_v1012]; rfl) h_v1008 h_v1011 hinv320 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1012, s321, hinv321, h_v1012⟩ growing hG carrying h_a0 h_v2 dropping h_v1008 h_v1011 he_v1012 hinv320 e_v1012 s320 v1008 v1011
    store_step with Store.literal_boolean_spec s321 true hinv321 h64 as ⟨v1013, s322, hinv322, h_v1013⟩ growing hG carrying h_a0 h_v2 h_v1012 dropping hinv321 s321
    store_step with ih.eo__24re_5fflatten s322 v1013 v2 _ _ hinv322 h64 (hG.rem hrem) h_v1013 h_v2 as ⟨v1014, s323, hinv323, h_v1014⟩ growing hG carrying h_a0 h_v1012 dropping h_v1013 h_v2 hinv322 s322 v1013 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s323 hinv323 h64 as ⟨v1015, s324, hinv324, h_v1015⟩ growing hG carrying h_a0 h_v1012 h_v1014 dropping hinv323 s323
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s324 _ _ rfl hinv324 h64 as ⟨v1016, s325, hinv325, h_v1016⟩ growing hG carrying h_a0 h_v1012 h_v1014 h_v1015 dropping hinv324 s324
    store_step with Store.apply_rep s325 v1015 v1016 _ _ hinv325 h64 h_v1015 h_v1016 (by ns_tac) (by ns_tac) as ⟨v1017, s326, hinv326, h_v1017⟩ growing hG carrying h_a0 h_v1012 h_v1014 dropping h_v1015 h_v1016 hinv325 s325 v1015 v1016
    store_step with ih.eo__24re_5frev_5fmap_5frev s326 v1014 v1017 _ _ hinv326 h64 (hG.rem hrem) h_v1014 h_v1017 as ⟨v1018, s327, hinv327, h_v1018⟩ growing hG carrying h_a0 h_v1012 dropping h_v1014 h_v1017 hinv326 s326 v1014 v1017
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s327 hinv327 h64 as ⟨v1019, s328, hinv328, h_v1019⟩ growing hG carrying h_a0 h_v1012 h_v1018 dropping hinv327 s327
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s328 hinv328 h64 as ⟨v1020, s329, hinv329, h_v1020⟩ growing hG carrying h_a0 h_v1012 h_v1018 h_v1019 dropping hinv328 s328
    step as ⟨e_v1021, he_v1021⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s329 e_v1021 (by rw [he_v1021]; rfl) h_v1020 h_a0 hinv329 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1021, s330, hinv330, h_v1021⟩ growing hG carrying h_v1012 h_v1018 h_v1019 dropping h_a0 h_v1020 he_v1021 hinv329 e_v1021 s329 v1020
    store_step with ih.eo__24str_5fflatten s330 v1021 _ hinv330 h64 (hG.rem hrem) h_v1021 as ⟨v1022, s331, hinv331, h_v1022⟩ growing hG carrying h_v1012 h_v1018 h_v1019 dropping h_v1021 hinv330 s330 v1021
    step as ⟨e_v1023, he_v1023⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s331 e_v1023 (by rw [he_v1023]; rfl) h_v1019 h_v1022 hinv331 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1023, s332, hinv332, h_v1023⟩ growing hG carrying h_v1012 h_v1018 dropping h_v1019 h_v1022 he_v1023 hinv331 e_v1023 s331 v1019 v1022
    store_step with ih.eo__24str_5fre_5fconsume_5frec s332 v1012 v1018 v1023 _ _ _ hinv332 h64 (hG.rem hrem) h_v1012 h_v1018 h_v1023 as ⟨v1024, s333, hinv333, h_v1024⟩ growing hG carrying dropping h_v1012 h_v1018 h_v1023 hinv332 s332 v1012 v1018 v1023
    store_step with ih.eo__24str_5fmembership_5fstr s333 v1024 _ hinv333 h64 (hG.rem hrem) h_v1024 as ⟨v1025, s334, hinv334, h_v1025⟩ growing hG carrying dropping h_v1024 hinv333 s333 v1024
    ite_done hinv334 hG with (eo_ite_false_rep _ hx_1003 h_v1025)
  · ite_branch hbv_1003
    ite_stuck hinv316 hG with hx_1003

set_option maxHeartbeats 5730000 in
/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1033 (n : Nat) (ih : Specs n) (s133 : Store) (v701 a0 v2 : Term) {x_v701 x_a0 x_v2 : Eo.Term}
    (hinv133 : s133.Inv) (h64 : Platform64) (hrem : s133.remaining ≤ n) (h_v701 : Represents.rep s133 v701 x_v701) (h_a0 : Represents.rep s133 a0 x_a0) (h_v2 : Represents.rep s133 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_75_eo__24str_5fre_5fconsume s133 v701 a0 v2 ⦃ r s' => s'.Inv ∧ s133.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v701 (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_75_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s133
  rcases Store.boolean_value_term h_v701 with ⟨hx_702, hbv_702⟩ | ⟨hx_702, hbv_702⟩ | ⟨hx_702, hbv_702⟩
  · ite_branch hbv_702
    store_step with Store.literal_boolean_spec s133 false hinv133 h64 as ⟨v702, s134, hinv134, h_v702⟩ growing hG carrying h_a0 h_v2 dropping h_v701
    ite_done hinv134 hG with (eo_ite_true_rep _ hx_702 h_v702)
  · ite_branch hbv_702
    store_step with CtorSpec.eo_str_2ein_5fre.constant s133 hinv133 h64 as ⟨v703, s134, hinv134, h_v703⟩ growing hG carrying h_a0 h_v2 dropping h_v701
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s134 hinv134 h64 as ⟨v704, s135, hinv135, h_v704⟩ growing hG carrying h_a0 h_v2 h_v703 dropping hinv134 s134
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s135 hinv135 h64 as ⟨v705, s136, hinv136, h_v705⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping hinv135 s135
    store_step with Store.literal_boolean_spec s136 true hinv136 h64 as ⟨v706, s137, hinv137, h_v706⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping hinv136 s136
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s137 hinv137 h64 as ⟨v707, s138, hinv138, h_v707⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping hinv137 s137
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v708, s139, hinv139, h_v708⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v707 dropping hinv138 s138
    step as ⟨e_v709, he_v709⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s139 e_v709 (by rw [he_v709]; rfl) h_v708 h_a0 hinv139 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v709, s140, hinv140, h_v709⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v707 dropping h_v708 he_v709 hinv139 e_v709 s139 v708
    store_step with ih.eo__24str_5fflatten s140 v709 _ hinv140 h64 (hG.rem hrem) h_v709 as ⟨v710, s141, hinv141, h_v710⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v707 dropping h_v709 hinv140 s140 v709
    step as ⟨e_v711, he_v711⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s141 e_v711 (by rw [he_v711]; rfl) h_v707 h_v710 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v711, s142, hinv142, h_v711⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v707 h_v710 he_v711 hinv141 e_v711 s141 v707 v710
    store_step with Store.literal_boolean_spec s142 true hinv142 h64 as ⟨v712, s143, hinv143, h_v712⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 dropping hinv142 s142
    store_step with ih.eo__24re_5fflatten s143 v712 v2 _ _ hinv143 h64 (hG.rem hrem) h_v712 h_v2 as ⟨v713, s144, hinv144, h_v713⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 dropping h_v712 hinv143 s143 v712
    store_step with CtorSpec.eo_str_2eto_5fre.constant s144 hinv144 h64 as ⟨v714, s145, hinv145, h_v714⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v713 dropping hinv144 s144
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s145 _ _ rfl hinv145 h64 as ⟨v715, s146, hinv146, h_v715⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v713 h_v714 dropping hinv145 s145
    store_step with Store.apply_rep s146 v714 v715 _ _ hinv146 h64 h_v714 h_v715 (by ns_tac) (by ns_tac) as ⟨v716, s147, hinv147, h_v716⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v713 dropping h_v714 h_v715 hinv146 s146 v714 v715
    store_step with ih.eo__24re_5frev_5fmap_5frev s147 v713 v716 _ _ hinv147 h64 (hG.rem hrem) h_v713 h_v716 as ⟨v717, s148, hinv148, h_v717⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 dropping h_v713 h_v716 hinv147 s147 v713 v716
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s148 hinv148 h64 as ⟨v718, s149, hinv149, h_v718⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 dropping hinv148 s148
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s149 hinv149 h64 as ⟨v719, s150, hinv150, h_v719⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 h_v718 dropping hinv149 s149
    step as ⟨e_v720, he_v720⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s150 e_v720 (by rw [he_v720]; rfl) h_v719 h_a0 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v720, s151, hinv151, h_v720⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 h_v718 dropping h_v719 he_v720 hinv150 e_v720 s150 v719
    store_step with ih.eo__24str_5fflatten s151 v720 _ hinv151 h64 (hG.rem hrem) h_v720 as ⟨v721, s152, hinv152, h_v721⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 h_v718 dropping h_v720 hinv151 s151 v720
    step as ⟨e_v722, he_v722⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s152 e_v722 (by rw [he_v722]; rfl) h_v718 h_v721 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v722, s153, hinv153, h_v722⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 dropping h_v718 h_v721 he_v722 hinv152 e_v722 s152 v718 v721
    store_step with ih.eo__24str_5fre_5fconsume_5frec s153 v711 v717 v722 _ _ _ hinv153 h64 (hG.rem hrem) h_v711 h_v717 h_v722 as ⟨v723, s154, hinv154, h_v723⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v711 h_v717 h_v722 hinv153 s153 v711 v717 v722
    store_step with ih.eo__24str_5fmembership_5fre s154 v723 _ hinv154 h64 (hG.rem hrem) h_v723 as ⟨v724, s155, hinv155, h_v724⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v723 hinv154 s154 v723
    store_step with CtorSpec.eo_str_2eto_5fre.constant s155 hinv155 h64 as ⟨v725, s156, hinv156, h_v725⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v724 dropping hinv155 s155
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s156 _ _ rfl hinv156 h64 as ⟨v726, s157, hinv157, h_v726⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v724 h_v725 dropping hinv156 s156
    store_step with Store.apply_rep s157 v725 v726 _ _ hinv157 h64 h_v725 h_v726 (by ns_tac) (by ns_tac) as ⟨v727, s158, hinv158, h_v727⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v724 dropping h_v725 h_v726 hinv157 s157 v725 v726
    step as ⟨e_v728, he_v728⟩
    store_step with Store.builtin_spec_eq s158 e_v728 (by rw [he_v728]; rfl) h_v724 h_v727 hinv158 h64 as ⟨v728, s159, hinv159, h_v728⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v724 h_v727 he_v728 hinv158 e_v728 s158 v724 v727
    step as ⟨e_v729, he_v729⟩
    store_step with Store.builtin_spec_not s159 e_v729 (by rw [he_v729]; rfl) h_v728 hinv159 h64 as ⟨v729, s160, hinv160, h_v729⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v728 he_v729 hinv159 e_v729 s159 v728
    step as ⟨e_v730, he_v730⟩
    store_step with Store.builtin_spec_and s160 e_v730 (by rw [he_v730]; rfl) h_v706 h_v729 hinv160 h64 as ⟨v730, s161, hinv161, h_v730⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v706 h_v729 he_v730 hinv160 e_v730 s160 v706 v729
    have h_ite_v754 := case_0_eo__24str_5fre_5fconsume_ite_v754 n ih s161 v730 a0 v2 hinv161 h64 (hG.rem hrem) h_v730 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v754 as ⟨v754, s162, hinv162, h_v754⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_ite_v754 h_v730 hinv161 s161 v730
    step as ⟨e_v755, he_v755⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s162 e_v755 (by rw [he_v755]; rfl) h_v705 h_v754 hinv162 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v755, s163, hinv163, h_v755⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v705 h_v754 he_v755 hinv162 e_v755 s162 v705 v754
    store_step with Store.literal_boolean_spec s163 true hinv163 h64 as ⟨v756, s164, hinv164, h_v756⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 dropping hinv163 s163
    store_step with Store.literal_boolean_spec s164 true hinv164 h64 as ⟨v757, s165, hinv165, h_v757⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping hinv164 s164
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s165 hinv165 h64 as ⟨v758, s166, hinv166, h_v758⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping hinv165 s165
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s166 hinv166 h64 as ⟨v759, s167, hinv167, h_v759⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v758 dropping hinv166 s166
    step as ⟨e_v760, he_v760⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s167 e_v760 (by rw [he_v760]; rfl) h_v759 h_a0 hinv167 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v760, s168, hinv168, h_v760⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v758 dropping h_v759 he_v760 hinv167 e_v760 s167 v759
    store_step with ih.eo__24str_5fflatten s168 v760 _ hinv168 h64 (hG.rem hrem) h_v760 as ⟨v761, s169, hinv169, h_v761⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v758 dropping h_v760 hinv168 s168 v760
    step as ⟨e_v762, he_v762⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s169 e_v762 (by rw [he_v762]; rfl) h_v758 h_v761 hinv169 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v762, s170, hinv170, h_v762⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v758 h_v761 he_v762 hinv169 e_v762 s169 v758 v761
    store_step with Store.literal_boolean_spec s170 true hinv170 h64 as ⟨v763, s171, hinv171, h_v763⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 dropping hinv170 s170
    store_step with ih.eo__24re_5fflatten s171 v763 v2 _ _ hinv171 h64 (hG.rem hrem) h_v763 h_v2 as ⟨v764, s172, hinv172, h_v764⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 dropping h_v763 hinv171 s171 v763
    store_step with CtorSpec.eo_str_2eto_5fre.constant s172 hinv172 h64 as ⟨v765, s173, hinv173, h_v765⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v764 dropping hinv172 s172
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s173 _ _ rfl hinv173 h64 as ⟨v766, s174, hinv174, h_v766⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v764 h_v765 dropping hinv173 s173
    store_step with Store.apply_rep s174 v765 v766 _ _ hinv174 h64 h_v765 h_v766 (by ns_tac) (by ns_tac) as ⟨v767, s175, hinv175, h_v767⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v764 dropping h_v765 h_v766 hinv174 s174 v765 v766
    store_step with ih.eo__24re_5frev_5fmap_5frev s175 v764 v767 _ _ hinv175 h64 (hG.rem hrem) h_v764 h_v767 as ⟨v768, s176, hinv176, h_v768⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 dropping h_v764 h_v767 hinv175 s175 v764 v767
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s176 hinv176 h64 as ⟨v769, s177, hinv177, h_v769⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 dropping hinv176 s176
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s177 hinv177 h64 as ⟨v770, s178, hinv178, h_v770⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 h_v769 dropping hinv177 s177
    step as ⟨e_v771, he_v771⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s178 e_v771 (by rw [he_v771]; rfl) h_v770 h_a0 hinv178 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v771, s179, hinv179, h_v771⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 h_v769 dropping h_v770 he_v771 hinv178 e_v771 s178 v770
    store_step with ih.eo__24str_5fflatten s179 v771 _ hinv179 h64 (hG.rem hrem) h_v771 as ⟨v772, s180, hinv180, h_v772⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 h_v769 dropping h_v771 hinv179 s179 v771
    step as ⟨e_v773, he_v773⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s180 e_v773 (by rw [he_v773]; rfl) h_v769 h_v772 hinv180 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v773, s181, hinv181, h_v773⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 dropping h_v769 h_v772 he_v773 hinv180 e_v773 s180 v769 v772
    store_step with ih.eo__24str_5fre_5fconsume_5frec s181 v762 v768 v773 _ _ _ hinv181 h64 (hG.rem hrem) h_v762 h_v768 h_v773 as ⟨v774, s182, hinv182, h_v774⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v762 h_v768 h_v773 hinv181 s181 v762 v768 v773
    store_step with ih.eo__24str_5fmembership_5fre s182 v774 _ hinv182 h64 (hG.rem hrem) h_v774 as ⟨v775, s183, hinv183, h_v775⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v774 hinv182 s182 v774
    store_step with CtorSpec.eo_str_2eto_5fre.constant s183 hinv183 h64 as ⟨v776, s184, hinv184, h_v776⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v775 dropping hinv183 s183
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s184 _ _ rfl hinv184 h64 as ⟨v777, s185, hinv185, h_v777⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v775 h_v776 dropping hinv184 s184
    store_step with Store.apply_rep s185 v776 v777 _ _ hinv185 h64 h_v776 h_v777 (by ns_tac) (by ns_tac) as ⟨v778, s186, hinv186, h_v778⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v775 dropping h_v776 h_v777 hinv185 s185 v776 v777
    step as ⟨e_v779, he_v779⟩
    store_step with Store.builtin_spec_eq s186 e_v779 (by rw [he_v779]; rfl) h_v775 h_v778 hinv186 h64 as ⟨v779, s187, hinv187, h_v779⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v775 h_v778 he_v779 hinv186 e_v779 s186 v775 v778
    step as ⟨e_v780, he_v780⟩
    store_step with Store.builtin_spec_not s187 e_v780 (by rw [he_v780]; rfl) h_v779 hinv187 h64 as ⟨v780, s188, hinv188, h_v780⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v779 he_v780 hinv187 e_v780 s187 v779
    step as ⟨e_v781, he_v781⟩
    store_step with Store.builtin_spec_and s188 e_v781 (by rw [he_v781]; rfl) h_v757 h_v780 hinv188 h64 as ⟨v781, s189, hinv189, h_v781⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v757 h_v780 he_v781 hinv188 e_v781 s188 v757 v780
    have h_ite_v806 := case_0_eo__24str_5fre_5fconsume_ite_v806 n ih s189 v781 v2 a0 hinv189 h64 (hG.rem hrem) h_v781 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v806 as ⟨v806, s190, hinv190, h_v806⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_ite_v806 h_v781 hinv189 s189 v781
    store_step with ih.eo__24re_5fflatten s190 v756 v806 _ _ hinv190 h64 (hG.rem hrem) h_v756 h_v806 as ⟨v807, s191, hinv191, h_v807⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 dropping h_v756 h_v806 hinv190 s190 v756 v806
    store_step with CtorSpec.eo_str_2eto_5fre.constant s191 hinv191 h64 as ⟨v808, s192, hinv192, h_v808⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v807 dropping hinv191 s191
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s192 _ _ rfl hinv192 h64 as ⟨v809, s193, hinv193, h_v809⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v807 h_v808 dropping hinv192 s192
    store_step with Store.apply_rep s193 v808 v809 _ _ hinv193 h64 h_v808 h_v809 (by ns_tac) (by ns_tac) as ⟨v810, s194, hinv194, h_v810⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v807 dropping h_v808 h_v809 hinv193 s193 v808 v809
    store_step with ih.eo__24re_5frev_5fmap_5frev s194 v807 v810 _ _ hinv194 h64 (hG.rem hrem) h_v807 h_v810 as ⟨v811, s195, hinv195, h_v811⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 dropping h_v807 h_v810 hinv194 s194 v807 v810
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s195 hinv195 h64 as ⟨v812, s196, hinv196, h_v812⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 dropping hinv195 s195
    store_step with Store.literal_boolean_spec s196 true hinv196 h64 as ⟨v813, s197, hinv197, h_v813⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping hinv196 s196
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s197 hinv197 h64 as ⟨v814, s198, hinv198, h_v814⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping hinv197 s197
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s198 hinv198 h64 as ⟨v815, s199, hinv199, h_v815⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v814 dropping hinv198 s198
    step as ⟨e_v816, he_v816⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s199 e_v816 (by rw [he_v816]; rfl) h_v815 h_a0 hinv199 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v816, s200, hinv200, h_v816⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v814 dropping h_v815 he_v816 hinv199 e_v816 s199 v815
    store_step with ih.eo__24str_5fflatten s200 v816 _ hinv200 h64 (hG.rem hrem) h_v816 as ⟨v817, s201, hinv201, h_v817⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v814 dropping h_v816 hinv200 s200 v816
    step as ⟨e_v818, he_v818⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s201 e_v818 (by rw [he_v818]; rfl) h_v814 h_v817 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v818, s202, hinv202, h_v818⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v814 h_v817 he_v818 hinv201 e_v818 s201 v814 v817
    store_step with Store.literal_boolean_spec s202 true hinv202 h64 as ⟨v819, s203, hinv203, h_v819⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 dropping hinv202 s202
    store_step with ih.eo__24re_5fflatten s203 v819 v2 _ _ hinv203 h64 (hG.rem hrem) h_v819 h_v2 as ⟨v820, s204, hinv204, h_v820⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 dropping h_v819 hinv203 s203 v819
    store_step with CtorSpec.eo_str_2eto_5fre.constant s204 hinv204 h64 as ⟨v821, s205, hinv205, h_v821⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v820 dropping hinv204 s204
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s205 _ _ rfl hinv205 h64 as ⟨v822, s206, hinv206, h_v822⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v820 h_v821 dropping hinv205 s205
    store_step with Store.apply_rep s206 v821 v822 _ _ hinv206 h64 h_v821 h_v822 (by ns_tac) (by ns_tac) as ⟨v823, s207, hinv207, h_v823⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v820 dropping h_v821 h_v822 hinv206 s206 v821 v822
    store_step with ih.eo__24re_5frev_5fmap_5frev s207 v820 v823 _ _ hinv207 h64 (hG.rem hrem) h_v820 h_v823 as ⟨v824, s208, hinv208, h_v824⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 dropping h_v820 h_v823 hinv207 s207 v820 v823
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s208 hinv208 h64 as ⟨v825, s209, hinv209, h_v825⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 dropping hinv208 s208
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s209 hinv209 h64 as ⟨v826, s210, hinv210, h_v826⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 h_v825 dropping hinv209 s209
    step as ⟨e_v827, he_v827⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s210 e_v827 (by rw [he_v827]; rfl) h_v826 h_a0 hinv210 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v827, s211, hinv211, h_v827⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 h_v825 dropping h_v826 he_v827 hinv210 e_v827 s210 v826
    store_step with ih.eo__24str_5fflatten s211 v827 _ hinv211 h64 (hG.rem hrem) h_v827 as ⟨v828, s212, hinv212, h_v828⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 h_v825 dropping h_v827 hinv211 s211 v827
    step as ⟨e_v829, he_v829⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s212 e_v829 (by rw [he_v829]; rfl) h_v825 h_v828 hinv212 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v829, s213, hinv213, h_v829⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 dropping h_v825 h_v828 he_v829 hinv212 e_v829 s212 v825 v828
    store_step with ih.eo__24str_5fre_5fconsume_5frec s213 v818 v824 v829 _ _ _ hinv213 h64 (hG.rem hrem) h_v818 h_v824 h_v829 as ⟨v830, s214, hinv214, h_v830⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v818 h_v824 h_v829 hinv213 s213 v818 v824 v829
    store_step with ih.eo__24str_5fmembership_5fre s214 v830 _ hinv214 h64 (hG.rem hrem) h_v830 as ⟨v831, s215, hinv215, h_v831⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v830 hinv214 s214 v830
    store_step with CtorSpec.eo_str_2eto_5fre.constant s215 hinv215 h64 as ⟨v832, s216, hinv216, h_v832⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v831 dropping hinv215 s215
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s216 _ _ rfl hinv216 h64 as ⟨v833, s217, hinv217, h_v833⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v831 h_v832 dropping hinv216 s216
    store_step with Store.apply_rep s217 v832 v833 _ _ hinv217 h64 h_v832 h_v833 (by ns_tac) (by ns_tac) as ⟨v834, s218, hinv218, h_v834⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v831 dropping h_v832 h_v833 hinv217 s217 v832 v833
    step as ⟨e_v835, he_v835⟩
    store_step with Store.builtin_spec_eq s218 e_v835 (by rw [he_v835]; rfl) h_v831 h_v834 hinv218 h64 as ⟨v835, s219, hinv219, h_v835⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v831 h_v834 he_v835 hinv218 e_v835 s218 v831 v834
    step as ⟨e_v836, he_v836⟩
    store_step with Store.builtin_spec_not s219 e_v836 (by rw [he_v836]; rfl) h_v835 hinv219 h64 as ⟨v836, s220, hinv220, h_v836⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v835 he_v836 hinv219 e_v836 s219 v835
    step as ⟨e_v837, he_v837⟩
    store_step with Store.builtin_spec_and s220 e_v837 (by rw [he_v837]; rfl) h_v813 h_v836 hinv220 h64 as ⟨v837, s221, hinv221, h_v837⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v813 h_v836 he_v837 hinv220 e_v837 s220 v813 v836
    have h_ite_v861 := case_0_eo__24str_5fre_5fconsume_ite_v861 n ih s221 v837 a0 v2 hinv221 h64 (hG.rem hrem) h_v837 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v861 as ⟨v861, s222, hinv222, h_v861⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_ite_v861 h_v837 hinv221 s221 v837
    step as ⟨e_v862, he_v862⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s222 e_v862 (by rw [he_v862]; rfl) h_v812 h_v861 hinv222 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v862, s223, hinv223, h_v862⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 dropping h_v812 h_v861 he_v862 hinv222 e_v862 s222 v812 v861
    store_step with ih.eo__24str_5fre_5fconsume_5frec s223 v755 v811 v862 _ _ _ hinv223 h64 (hG.rem hrem) h_v755 h_v811 h_v862 as ⟨v863, s224, hinv224, h_v863⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v755 h_v811 h_v862 hinv223 s223 v755 v811 v862
    store_step with ih.eo__24str_5fmembership_5fstr s224 v863 _ hinv224 h64 (hG.rem hrem) h_v863 as ⟨v864, s225, hinv225, h_v864⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v863 hinv224 s224 v863
    store_step with ih.eo__24str_5fcollect s225 v864 _ hinv225 h64 (hG.rem hrem) h_v864 as ⟨v865, s226, hinv226, h_v865⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v864 hinv225 s225 v864
    step as ⟨e_v866, he_v866⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s226 e_v866 (by rw [he_v866]; rfl) h_v704 h_v865 hinv226 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v866, s227, hinv227, h_v866⟩ growing hG carrying h_a0 h_v2 h_v703 dropping h_v704 h_v865 he_v866 hinv226 e_v866 s226 v704 v865
    store_step with Store.apply_mk_rep s227 v703 v866 _ _ hinv227 h64 h_v703 h_v866 as ⟨v867, s228, hinv228, h_v867⟩ growing hG carrying h_a0 h_v2 dropping h_v703 h_v866 hinv227 s227 v703 v866
    store_step with CtorSpec.eo_re_2e_2b_2b.constant s228 hinv228 h64 as ⟨v868, s229, hinv229, h_v868⟩ growing hG carrying h_a0 h_v2 h_v867 dropping hinv228 s228
    store_step with Store.literal_boolean_spec s229 true hinv229 h64 as ⟨v869, s230, hinv230, h_v869⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 dropping hinv229 s229
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s230 hinv230 h64 as ⟨v870, s231, hinv231, h_v870⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 dropping hinv230 s230
    store_step with Store.literal_boolean_spec s231 true hinv231 h64 as ⟨v871, s232, hinv232, h_v871⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping hinv231 s231
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s232 hinv232 h64 as ⟨v872, s233, hinv233, h_v872⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping hinv232 s232
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s233 hinv233 h64 as ⟨v873, s234, hinv234, h_v873⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v872 dropping hinv233 s233
    step as ⟨e_v874, he_v874⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s234 e_v874 (by rw [he_v874]; rfl) h_v873 h_a0 hinv234 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v874, s235, hinv235, h_v874⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v872 dropping h_v873 he_v874 hinv234 e_v874 s234 v873
    store_step with ih.eo__24str_5fflatten s235 v874 _ hinv235 h64 (hG.rem hrem) h_v874 as ⟨v875, s236, hinv236, h_v875⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v872 dropping h_v874 hinv235 s235 v874
    step as ⟨e_v876, he_v876⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s236 e_v876 (by rw [he_v876]; rfl) h_v872 h_v875 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v876, s237, hinv237, h_v876⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v872 h_v875 he_v876 hinv236 e_v876 s236 v872 v875
    store_step with Store.literal_boolean_spec s237 true hinv237 h64 as ⟨v877, s238, hinv238, h_v877⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 dropping hinv237 s237
    store_step with ih.eo__24re_5fflatten s238 v877 v2 _ _ hinv238 h64 (hG.rem hrem) h_v877 h_v2 as ⟨v878, s239, hinv239, h_v878⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 dropping h_v877 hinv238 s238 v877
    store_step with CtorSpec.eo_str_2eto_5fre.constant s239 hinv239 h64 as ⟨v879, s240, hinv240, h_v879⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v878 dropping hinv239 s239
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s240 _ _ rfl hinv240 h64 as ⟨v880, s241, hinv241, h_v880⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v878 h_v879 dropping hinv240 s240
    store_step with Store.apply_rep s241 v879 v880 _ _ hinv241 h64 h_v879 h_v880 (by ns_tac) (by ns_tac) as ⟨v881, s242, hinv242, h_v881⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v878 dropping h_v879 h_v880 hinv241 s241 v879 v880
    store_step with ih.eo__24re_5frev_5fmap_5frev s242 v878 v881 _ _ hinv242 h64 (hG.rem hrem) h_v878 h_v881 as ⟨v882, s243, hinv243, h_v882⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 dropping h_v878 h_v881 hinv242 s242 v878 v881
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s243 hinv243 h64 as ⟨v883, s244, hinv244, h_v883⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 dropping hinv243 s243
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s244 hinv244 h64 as ⟨v884, s245, hinv245, h_v884⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 h_v883 dropping hinv244 s244
    step as ⟨e_v885, he_v885⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s245 e_v885 (by rw [he_v885]; rfl) h_v884 h_a0 hinv245 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v885, s246, hinv246, h_v885⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 h_v883 dropping h_v884 he_v885 hinv245 e_v885 s245 v884
    store_step with ih.eo__24str_5fflatten s246 v885 _ hinv246 h64 (hG.rem hrem) h_v885 as ⟨v886, s247, hinv247, h_v886⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 h_v883 dropping h_v885 hinv246 s246 v885
    step as ⟨e_v887, he_v887⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s247 e_v887 (by rw [he_v887]; rfl) h_v883 h_v886 hinv247 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v887, s248, hinv248, h_v887⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 dropping h_v883 h_v886 he_v887 hinv247 e_v887 s247 v883 v886
    store_step with ih.eo__24str_5fre_5fconsume_5frec s248 v876 v882 v887 _ _ _ hinv248 h64 (hG.rem hrem) h_v876 h_v882 h_v887 as ⟨v888, s249, hinv249, h_v888⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v876 h_v882 h_v887 hinv248 s248 v876 v882 v887
    store_step with ih.eo__24str_5fmembership_5fre s249 v888 _ hinv249 h64 (hG.rem hrem) h_v888 as ⟨v889, s250, hinv250, h_v889⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v888 hinv249 s249 v888
    store_step with CtorSpec.eo_str_2eto_5fre.constant s250 hinv250 h64 as ⟨v890, s251, hinv251, h_v890⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v889 dropping hinv250 s250
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s251 _ _ rfl hinv251 h64 as ⟨v891, s252, hinv252, h_v891⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v889 h_v890 dropping hinv251 s251
    store_step with Store.apply_rep s252 v890 v891 _ _ hinv252 h64 h_v890 h_v891 (by ns_tac) (by ns_tac) as ⟨v892, s253, hinv253, h_v892⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v889 dropping h_v890 h_v891 hinv252 s252 v890 v891
    step as ⟨e_v893, he_v893⟩
    store_step with Store.builtin_spec_eq s253 e_v893 (by rw [he_v893]; rfl) h_v889 h_v892 hinv253 h64 as ⟨v893, s254, hinv254, h_v893⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v889 h_v892 he_v893 hinv253 e_v893 s253 v889 v892
    step as ⟨e_v894, he_v894⟩
    store_step with Store.builtin_spec_not s254 e_v894 (by rw [he_v894]; rfl) h_v893 hinv254 h64 as ⟨v894, s255, hinv255, h_v894⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v893 he_v894 hinv254 e_v894 s254 v893
    step as ⟨e_v895, he_v895⟩
    store_step with Store.builtin_spec_and s255 e_v895 (by rw [he_v895]; rfl) h_v871 h_v894 hinv255 h64 as ⟨v895, s256, hinv256, h_v895⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v871 h_v894 he_v895 hinv255 e_v895 s255 v871 v894
    have h_ite_v919 := case_0_eo__24str_5fre_5fconsume_ite_v919 n ih s256 v895 a0 v2 hinv256 h64 (hG.rem hrem) h_v895 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v919 as ⟨v919, s257, hinv257, h_v919⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_ite_v919 h_v895 hinv256 s256 v895
    step as ⟨e_v920, he_v920⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s257 e_v920 (by rw [he_v920]; rfl) h_v870 h_v919 hinv257 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v920, s258, hinv258, h_v920⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 dropping h_v870 h_v919 he_v920 hinv257 e_v920 s257 v870 v919
    store_step with Store.literal_boolean_spec s258 true hinv258 h64 as ⟨v921, s259, hinv259, h_v921⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 dropping hinv258 s258
    store_step with Store.literal_boolean_spec s259 true hinv259 h64 as ⟨v922, s260, hinv260, h_v922⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping hinv259 s259
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s260 hinv260 h64 as ⟨v923, s261, hinv261, h_v923⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping hinv260 s260
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s261 hinv261 h64 as ⟨v924, s262, hinv262, h_v924⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v923 dropping hinv261 s261
    step as ⟨e_v925, he_v925⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s262 e_v925 (by rw [he_v925]; rfl) h_v924 h_a0 hinv262 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v925, s263, hinv263, h_v925⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v923 dropping h_v924 he_v925 hinv262 e_v925 s262 v924
    store_step with ih.eo__24str_5fflatten s263 v925 _ hinv263 h64 (hG.rem hrem) h_v925 as ⟨v926, s264, hinv264, h_v926⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v923 dropping h_v925 hinv263 s263 v925
    step as ⟨e_v927, he_v927⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s264 e_v927 (by rw [he_v927]; rfl) h_v923 h_v926 hinv264 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v927, s265, hinv265, h_v927⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v923 h_v926 he_v927 hinv264 e_v927 s264 v923 v926
    store_step with Store.literal_boolean_spec s265 true hinv265 h64 as ⟨v928, s266, hinv266, h_v928⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 dropping hinv265 s265
    store_step with ih.eo__24re_5fflatten s266 v928 v2 _ _ hinv266 h64 (hG.rem hrem) h_v928 h_v2 as ⟨v929, s267, hinv267, h_v929⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 dropping h_v928 hinv266 s266 v928
    store_step with CtorSpec.eo_str_2eto_5fre.constant s267 hinv267 h64 as ⟨v930, s268, hinv268, h_v930⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v929 dropping hinv267 s267
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s268 _ _ rfl hinv268 h64 as ⟨v931, s269, hinv269, h_v931⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v929 h_v930 dropping hinv268 s268
    store_step with Store.apply_rep s269 v930 v931 _ _ hinv269 h64 h_v930 h_v931 (by ns_tac) (by ns_tac) as ⟨v932, s270, hinv270, h_v932⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v929 dropping h_v930 h_v931 hinv269 s269 v930 v931
    store_step with ih.eo__24re_5frev_5fmap_5frev s270 v929 v932 _ _ hinv270 h64 (hG.rem hrem) h_v929 h_v932 as ⟨v933, s271, hinv271, h_v933⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 dropping h_v929 h_v932 hinv270 s270 v929 v932
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s271 hinv271 h64 as ⟨v934, s272, hinv272, h_v934⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 dropping hinv271 s271
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s272 hinv272 h64 as ⟨v935, s273, hinv273, h_v935⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 h_v934 dropping hinv272 s272
    step as ⟨e_v936, he_v936⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s273 e_v936 (by rw [he_v936]; rfl) h_v935 h_a0 hinv273 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v936, s274, hinv274, h_v936⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 h_v934 dropping h_v935 he_v936 hinv273 e_v936 s273 v935
    store_step with ih.eo__24str_5fflatten s274 v936 _ hinv274 h64 (hG.rem hrem) h_v936 as ⟨v937, s275, hinv275, h_v937⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 h_v934 dropping h_v936 hinv274 s274 v936
    step as ⟨e_v938, he_v938⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s275 e_v938 (by rw [he_v938]; rfl) h_v934 h_v937 hinv275 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v938, s276, hinv276, h_v938⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 dropping h_v934 h_v937 he_v938 hinv275 e_v938 s275 v934 v937
    store_step with ih.eo__24str_5fre_5fconsume_5frec s276 v927 v933 v938 _ _ _ hinv276 h64 (hG.rem hrem) h_v927 h_v933 h_v938 as ⟨v939, s277, hinv277, h_v939⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v927 h_v933 h_v938 hinv276 s276 v927 v933 v938
    store_step with ih.eo__24str_5fmembership_5fre s277 v939 _ hinv277 h64 (hG.rem hrem) h_v939 as ⟨v940, s278, hinv278, h_v940⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v939 hinv277 s277 v939
    store_step with CtorSpec.eo_str_2eto_5fre.constant s278 hinv278 h64 as ⟨v941, s279, hinv279, h_v941⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v940 dropping hinv278 s278
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s279 _ _ rfl hinv279 h64 as ⟨v942, s280, hinv280, h_v942⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v940 h_v941 dropping hinv279 s279
    store_step with Store.apply_rep s280 v941 v942 _ _ hinv280 h64 h_v941 h_v942 (by ns_tac) (by ns_tac) as ⟨v943, s281, hinv281, h_v943⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v940 dropping h_v941 h_v942 hinv280 s280 v941 v942
    step as ⟨e_v944, he_v944⟩
    store_step with Store.builtin_spec_eq s281 e_v944 (by rw [he_v944]; rfl) h_v940 h_v943 hinv281 h64 as ⟨v944, s282, hinv282, h_v944⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v940 h_v943 he_v944 hinv281 e_v944 s281 v940 v943
    step as ⟨e_v945, he_v945⟩
    store_step with Store.builtin_spec_not s282 e_v945 (by rw [he_v945]; rfl) h_v944 hinv282 h64 as ⟨v945, s283, hinv283, h_v945⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v944 he_v945 hinv282 e_v945 s282 v944
    step as ⟨e_v946, he_v946⟩
    store_step with Store.builtin_spec_and s283 e_v946 (by rw [he_v946]; rfl) h_v922 h_v945 hinv283 h64 as ⟨v946, s284, hinv284, h_v946⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v922 h_v945 he_v946 hinv283 e_v946 s283 v922 v945
    have h_ite_v971 := case_0_eo__24str_5fre_5fconsume_ite_v971 n ih s284 v946 v2 a0 hinv284 h64 (hG.rem hrem) h_v946 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v971 as ⟨v971, s285, hinv285, h_v971⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_ite_v971 h_v946 hinv284 s284 v946
    store_step with ih.eo__24re_5fflatten s285 v921 v971 _ _ hinv285 h64 (hG.rem hrem) h_v921 h_v971 as ⟨v972, s286, hinv286, h_v972⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 dropping h_v921 h_v971 hinv285 s285 v921 v971
    store_step with CtorSpec.eo_str_2eto_5fre.constant s286 hinv286 h64 as ⟨v973, s287, hinv287, h_v973⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v972 dropping hinv286 s286
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s287 _ _ rfl hinv287 h64 as ⟨v974, s288, hinv288, h_v974⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v972 h_v973 dropping hinv287 s287
    store_step with Store.apply_rep s288 v973 v974 _ _ hinv288 h64 h_v973 h_v974 (by ns_tac) (by ns_tac) as ⟨v975, s289, hinv289, h_v975⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v972 dropping h_v973 h_v974 hinv288 s288 v973 v974
    store_step with ih.eo__24re_5frev_5fmap_5frev s289 v972 v975 _ _ hinv289 h64 (hG.rem hrem) h_v972 h_v975 as ⟨v976, s290, hinv290, h_v976⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 dropping h_v972 h_v975 hinv289 s289 v972 v975
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s290 hinv290 h64 as ⟨v977, s291, hinv291, h_v977⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 dropping hinv290 s290
    store_step with Store.literal_boolean_spec s291 true hinv291 h64 as ⟨v978, s292, hinv292, h_v978⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping hinv291 s291
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s292 hinv292 h64 as ⟨v979, s293, hinv293, h_v979⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping hinv292 s292
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s293 hinv293 h64 as ⟨v980, s294, hinv294, h_v980⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v979 dropping hinv293 s293
    step as ⟨e_v981, he_v981⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s294 e_v981 (by rw [he_v981]; rfl) h_v980 h_a0 hinv294 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v981, s295, hinv295, h_v981⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v979 dropping h_v980 he_v981 hinv294 e_v981 s294 v980
    store_step with ih.eo__24str_5fflatten s295 v981 _ hinv295 h64 (hG.rem hrem) h_v981 as ⟨v982, s296, hinv296, h_v982⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v979 dropping h_v981 hinv295 s295 v981
    step as ⟨e_v983, he_v983⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s296 e_v983 (by rw [he_v983]; rfl) h_v979 h_v982 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v983, s297, hinv297, h_v983⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v979 h_v982 he_v983 hinv296 e_v983 s296 v979 v982
    store_step with Store.literal_boolean_spec s297 true hinv297 h64 as ⟨v984, s298, hinv298, h_v984⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 dropping hinv297 s297
    store_step with ih.eo__24re_5fflatten s298 v984 v2 _ _ hinv298 h64 (hG.rem hrem) h_v984 h_v2 as ⟨v985, s299, hinv299, h_v985⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 dropping h_v984 hinv298 s298 v984
    store_step with CtorSpec.eo_str_2eto_5fre.constant s299 hinv299 h64 as ⟨v986, s300, hinv300, h_v986⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v985 dropping hinv299 s299
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s300 _ _ rfl hinv300 h64 as ⟨v987, s301, hinv301, h_v987⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v985 h_v986 dropping hinv300 s300
    store_step with Store.apply_rep s301 v986 v987 _ _ hinv301 h64 h_v986 h_v987 (by ns_tac) (by ns_tac) as ⟨v988, s302, hinv302, h_v988⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v985 dropping h_v986 h_v987 hinv301 s301 v986 v987
    store_step with ih.eo__24re_5frev_5fmap_5frev s302 v985 v988 _ _ hinv302 h64 (hG.rem hrem) h_v985 h_v988 as ⟨v989, s303, hinv303, h_v989⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 dropping h_v985 h_v988 hinv302 s302 v985 v988
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s303 hinv303 h64 as ⟨v990, s304, hinv304, h_v990⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 dropping hinv303 s303
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s304 hinv304 h64 as ⟨v991, s305, hinv305, h_v991⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 h_v990 dropping hinv304 s304
    step as ⟨e_v992, he_v992⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s305 e_v992 (by rw [he_v992]; rfl) h_v991 h_a0 hinv305 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v992, s306, hinv306, h_v992⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 h_v990 dropping h_v991 he_v992 hinv305 e_v992 s305 v991
    store_step with ih.eo__24str_5fflatten s306 v992 _ hinv306 h64 (hG.rem hrem) h_v992 as ⟨v993, s307, hinv307, h_v993⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 h_v990 dropping h_v992 hinv306 s306 v992
    step as ⟨e_v994, he_v994⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s307 e_v994 (by rw [he_v994]; rfl) h_v990 h_v993 hinv307 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v994, s308, hinv308, h_v994⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 dropping h_v990 h_v993 he_v994 hinv307 e_v994 s307 v990 v993
    store_step with ih.eo__24str_5fre_5fconsume_5frec s308 v983 v989 v994 _ _ _ hinv308 h64 (hG.rem hrem) h_v983 h_v989 h_v994 as ⟨v995, s309, hinv309, h_v995⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v983 h_v989 h_v994 hinv308 s308 v983 v989 v994
    store_step with ih.eo__24str_5fmembership_5fre s309 v995 _ hinv309 h64 (hG.rem hrem) h_v995 as ⟨v996, s310, hinv310, h_v996⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v995 hinv309 s309 v995
    store_step with CtorSpec.eo_str_2eto_5fre.constant s310 hinv310 h64 as ⟨v997, s311, hinv311, h_v997⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v996 dropping hinv310 s310
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s311 _ _ rfl hinv311 h64 as ⟨v998, s312, hinv312, h_v998⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v996 h_v997 dropping hinv311 s311
    store_step with Store.apply_rep s312 v997 v998 _ _ hinv312 h64 h_v997 h_v998 (by ns_tac) (by ns_tac) as ⟨v999, s313, hinv313, h_v999⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v996 dropping h_v997 h_v998 hinv312 s312 v997 v998
    step as ⟨e_v1000, he_v1000⟩
    store_step with Store.builtin_spec_eq s313 e_v1000 (by rw [he_v1000]; rfl) h_v996 h_v999 hinv313 h64 as ⟨v1000, s314, hinv314, h_v1000⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v996 h_v999 he_v1000 hinv313 e_v1000 s313 v996 v999
    step as ⟨e_v1001, he_v1001⟩
    store_step with Store.builtin_spec_not s314 e_v1001 (by rw [he_v1001]; rfl) h_v1000 hinv314 h64 as ⟨v1001, s315, hinv315, h_v1001⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v1000 he_v1001 hinv314 e_v1001 s314 v1000
    step as ⟨e_v1002, he_v1002⟩
    store_step with Store.builtin_spec_and s315 e_v1002 (by rw [he_v1002]; rfl) h_v978 h_v1001 hinv315 h64 as ⟨v1002, s316, hinv316, h_v1002⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1001 h_v978 he_v1002 hinv315 e_v1002 s315 v1001 v978
    have h_ite_v1026 := case_0_eo__24str_5fre_5fconsume_ite_v1026 n ih s316 v1002 a0 v2 hinv316 h64 (hG.rem hrem) h_v1002 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1026 as ⟨v1026, s317, hinv317, h_v1026⟩ growing hG carrying h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_a0 h_ite_v1026 h_v1002 h_v2 hinv316 s316 v1002 v2
    step as ⟨e_v1027, he_v1027⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s317 e_v1027 (by rw [he_v1027]; rfl) h_v977 h_v1026 hinv317 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1027, s318, hinv318, h_v1027⟩ growing hG carrying h_v867 h_v868 h_v869 h_v920 h_v976 dropping h_v1026 h_v977 he_v1027 hinv317 e_v1027 s317 v1026 v977
    store_step with ih.eo__24str_5fre_5fconsume_5frec s318 v920 v976 v1027 _ _ _ hinv318 h64 (hG.rem hrem) h_v920 h_v976 h_v1027 as ⟨v1028, s319, hinv319, h_v1028⟩ growing hG carrying h_v867 h_v868 h_v869 dropping h_v1027 h_v920 h_v976 hinv318 s318 v1027 v920 v976
    store_step with ih.eo__24str_5fmembership_5fre s319 v1028 _ hinv319 h64 (hG.rem hrem) h_v1028 as ⟨v1029, s320, hinv320, h_v1029⟩ growing hG carrying h_v867 h_v868 h_v869 dropping h_v1028 hinv319 s319 v1028
    store_step with ih.eo__24re_5funflatten s320 v869 v1029 _ _ hinv320 h64 (hG.rem hrem) h_v869 h_v1029 as ⟨v1030, s321, hinv321, h_v1030⟩ growing hG carrying h_v867 h_v868 dropping h_v1029 h_v869 hinv320 s320 v1029 v869
    step as ⟨e_v1031, he_v1031⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s321 e_v1031 (by rw [he_v1031]; rfl) h_v868 h_v1030 hinv321 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v1031, s322, hinv322, h_v1031⟩ growing hG carrying h_v867 dropping h_v1030 h_v868 he_v1031 hinv321 e_v1031 s321 v1030 v868
    store_step with Store.apply_mk_rep s322 v867 v1031 _ _ hinv322 h64 h_v867 h_v1031 as ⟨v1032, s323, hinv323, h_v1032⟩ growing hG carrying dropping h_v1031 h_v867 hinv322 s322 v1031 v867
    ite_done hinv323 hG with (eo_ite_false_rep _ hx_702 h_v1032)
  · ite_branch hbv_702
    ite_stuck hinv133 hG with hx_702

set_option maxHeartbeats 4170000 in
/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1034 (n : Nat) (ih : Specs n) (s42 : Store) (v539 a0 v2 : Term) {x_v539 x_a0 x_v2 : Eo.Term}
    (hinv42 : s42.Inv) (h64 : Platform64) (hrem : s42.remaining ≤ n) (h_v539 : Represents.rep s42 v539 x_v539) (h_a0 : Represents.rep s42 a0 x_a0) (h_v2 : Represents.rep s42 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_83_eo__24str_5fre_5fconsume s42 v539 a0 v2 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v539 (Eo.Term.Boolean false) (Eo.__eo_ite (Eo.__eo_eq (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))) (Eo.Term.Boolean false)) (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_83_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s42
  rcases Store.boolean_value_term h_v539 with ⟨hx_540, hbv_540⟩ | ⟨hx_540, hbv_540⟩ | ⟨hx_540, hbv_540⟩
  · ite_branch hbv_540
    store_step with Store.literal_boolean_spec s42 false hinv42 h64 as ⟨v540, s43, hinv43, h_v540⟩ growing hG carrying h_a0 h_v2 dropping h_v539
    ite_done hinv43 hG with (eo_ite_true_rep _ hx_540 h_v540)
  · ite_branch hbv_540
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v541, s43, hinv43, h_v541⟩ growing hG carrying h_a0 h_v2 dropping h_v539
    store_step with Store.literal_boolean_spec s43 true hinv43 h64 as ⟨v542, s44, hinv44, h_v542⟩ growing hG carrying h_a0 h_v2 h_v541 dropping hinv43 s43
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v543, s45, hinv45, h_v543⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping hinv44 s44
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v544, s46, hinv46, h_v544⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v543 dropping hinv45 s45
    step as ⟨e_v545, he_v545⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v545 (by rw [he_v545]; rfl) h_v544 h_a0 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v545, s47, hinv47, h_v545⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v543 dropping h_v544 he_v545 hinv46 e_v545 s46 v544
    store_step with ih.eo__24str_5fflatten s47 v545 _ hinv47 h64 (hG.rem hrem) h_v545 as ⟨v546, s48, hinv48, h_v546⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v543 dropping h_v545 hinv47 s47 v545
    step as ⟨e_v547, he_v547⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v547 (by rw [he_v547]; rfl) h_v543 h_v546 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v547, s49, hinv49, h_v547⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v543 h_v546 he_v547 hinv48 e_v547 s48 v543 v546
    store_step with Store.literal_boolean_spec s49 true hinv49 h64 as ⟨v548, s50, hinv50, h_v548⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 dropping hinv49 s49
    store_step with ih.eo__24re_5fflatten s50 v548 v2 _ _ hinv50 h64 (hG.rem hrem) h_v548 h_v2 as ⟨v549, s51, hinv51, h_v549⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 dropping h_v548 hinv50 s50 v548
    store_step with CtorSpec.eo_str_2eto_5fre.constant s51 hinv51 h64 as ⟨v550, s52, hinv52, h_v550⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v549 dropping hinv51 s51
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s52 _ _ rfl hinv52 h64 as ⟨v551, s53, hinv53, h_v551⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v549 h_v550 dropping hinv52 s52
    store_step with Store.apply_rep s53 v550 v551 _ _ hinv53 h64 h_v550 h_v551 (by ns_tac) (by ns_tac) as ⟨v552, s54, hinv54, h_v552⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v549 dropping h_v550 h_v551 hinv53 s53 v550 v551
    store_step with ih.eo__24re_5frev_5fmap_5frev s54 v549 v552 _ _ hinv54 h64 (hG.rem hrem) h_v549 h_v552 as ⟨v553, s55, hinv55, h_v553⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 dropping h_v549 h_v552 hinv54 s54 v549 v552
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s55 hinv55 h64 as ⟨v554, s56, hinv56, h_v554⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 dropping hinv55 s55
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v555, s57, hinv57, h_v555⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 h_v554 dropping hinv56 s56
    step as ⟨e_v556, he_v556⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s57 e_v556 (by rw [he_v556]; rfl) h_v555 h_a0 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v556, s58, hinv58, h_v556⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 h_v554 dropping h_v555 he_v556 hinv57 e_v556 s57 v555
    store_step with ih.eo__24str_5fflatten s58 v556 _ hinv58 h64 (hG.rem hrem) h_v556 as ⟨v557, s59, hinv59, h_v557⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 h_v554 dropping h_v556 hinv58 s58 v556
    step as ⟨e_v558, he_v558⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s59 e_v558 (by rw [he_v558]; rfl) h_v554 h_v557 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v558, s60, hinv60, h_v558⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 dropping h_v554 h_v557 he_v558 hinv59 e_v558 s59 v554 v557
    store_step with ih.eo__24str_5fre_5fconsume_5frec s60 v547 v553 v558 _ _ _ hinv60 h64 (hG.rem hrem) h_v547 h_v553 h_v558 as ⟨v559, s61, hinv61, h_v559⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v547 h_v553 h_v558 hinv60 s60 v547 v553 v558
    store_step with ih.eo__24str_5fmembership_5fre s61 v559 _ hinv61 h64 (hG.rem hrem) h_v559 as ⟨v560, s62, hinv62, h_v560⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v559 hinv61 s61 v559
    store_step with CtorSpec.eo_str_2eto_5fre.constant s62 hinv62 h64 as ⟨v561, s63, hinv63, h_v561⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v560 dropping hinv62 s62
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s63 _ _ rfl hinv63 h64 as ⟨v562, s64, hinv64, h_v562⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v560 h_v561 dropping hinv63 s63
    store_step with Store.apply_rep s64 v561 v562 _ _ hinv64 h64 h_v561 h_v562 (by ns_tac) (by ns_tac) as ⟨v563, s65, hinv65, h_v563⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v560 dropping h_v561 h_v562 hinv64 s64 v561 v562
    step as ⟨e_v564, he_v564⟩
    store_step with Store.builtin_spec_eq s65 e_v564 (by rw [he_v564]; rfl) h_v560 h_v563 hinv65 h64 as ⟨v564, s66, hinv66, h_v564⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v560 h_v563 he_v564 hinv65 e_v564 s65 v560 v563
    step as ⟨e_v565, he_v565⟩
    store_step with Store.builtin_spec_not s66 e_v565 (by rw [he_v565]; rfl) h_v564 hinv66 h64 as ⟨v565, s67, hinv67, h_v565⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v564 he_v565 hinv66 e_v565 s66 v564
    step as ⟨e_v566, he_v566⟩
    store_step with Store.builtin_spec_and s67 e_v566 (by rw [he_v566]; rfl) h_v542 h_v565 hinv67 h64 as ⟨v566, s68, hinv68, h_v566⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v542 h_v565 he_v566 hinv67 e_v566 s67 v542 v565
    have h_ite_v590 := (show if_43_eo__24str_5fre_5fconsume s68 v566 a0 v2 ⦃ r s' => s'.Inv ∧ s68.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_43_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s68
      rcases Store.boolean_value_term h_v566 with ⟨hx_567, hbv_567⟩ | ⟨hx_567, hbv_567⟩ | ⟨hx_567, hbv_567⟩
      · ite_branch hbv_567
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v567, s69, hinv69, h_v567⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v566 v566
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v568, s70, hinv70, h_v568⟩ growing hG carrying h_a0 h_v2 h_v541 h_v567 dropping
        step as ⟨e_v569, he_v569⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v569 (by rw [he_v569]; rfl) h_v568 h_a0 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v569, s71, hinv71, h_v569⟩ growing hG carrying h_a0 h_v2 h_v541 h_v567 dropping h_v568 he_v569 e_v569 v568
        store_step with ih.eo__24str_5fflatten s71 v569 _ hinv71 h64 (hG.rem hrem) h_v569 as ⟨v570, s72, hinv72, h_v570⟩ growing hG carrying h_a0 h_v2 h_v541 h_v567 dropping h_v569 v569
        step as ⟨e_v571, he_v571⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v571 (by rw [he_v571]; rfl) h_v567 h_v570 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v571, s73, hinv73, h_v571⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v567 h_v570 he_v571 e_v571 v567 v570
        ite_done hinv73 hG with (eo_ite_true_rep _ hx_567 h_v571)
      · ite_branch hbv_567
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s68 hinv68 h64 as ⟨v572, s69, hinv69, h_v572⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v566 v566
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v573, s70, hinv70, h_v573⟩ growing hG carrying h_a0 h_v2 h_v541 h_v572 dropping
        step as ⟨e_v574, he_v574⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v574 (by rw [he_v574]; rfl) h_v573 h_a0 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v574, s71, hinv71, h_v574⟩ growing hG carrying h_a0 h_v2 h_v541 h_v572 dropping h_v573 he_v574 e_v574 v573
        store_step with ih.eo__24str_5fflatten s71 v574 _ hinv71 h64 (hG.rem hrem) h_v574 as ⟨v575, s72, hinv72, h_v575⟩ growing hG carrying h_a0 h_v2 h_v541 h_v572 dropping h_v574 v574
        step as ⟨e_v576, he_v576⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v576 (by rw [he_v576]; rfl) h_v572 h_v575 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v576, s73, hinv73, h_v576⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v572 h_v575 he_v576 e_v576 v572 v575
        store_step with Store.literal_boolean_spec s73 true hinv73 h64 as ⟨v577, s74, hinv74, h_v577⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 dropping
        store_step with ih.eo__24re_5fflatten s74 v577 v2 _ _ hinv74 h64 (hG.rem hrem) h_v577 h_v2 as ⟨v578, s75, hinv75, h_v578⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 dropping h_v577 v577
        store_step with CtorSpec.eo_str_2eto_5fre.constant s75 hinv75 h64 as ⟨v579, s76, hinv76, h_v579⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v578 dropping
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v580, s77, hinv77, h_v580⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v578 h_v579 dropping
        store_step with Store.apply_rep s77 v579 v580 _ _ hinv77 h64 h_v579 h_v580 (by ns_tac) (by ns_tac) as ⟨v581, s78, hinv78, h_v581⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v578 dropping h_v579 h_v580 v579 v580
        store_step with ih.eo__24re_5frev_5fmap_5frev s78 v578 v581 _ _ hinv78 h64 (hG.rem hrem) h_v578 h_v581 as ⟨v582, s79, hinv79, h_v582⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 dropping h_v578 h_v581 v578 v581
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v583, s80, hinv80, h_v583⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v584, s81, hinv81, h_v584⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 h_v583 dropping
        step as ⟨e_v585, he_v585⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v585 (by rw [he_v585]; rfl) h_v584 h_a0 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v585, s82, hinv82, h_v585⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 h_v583 dropping h_v584 he_v585 e_v585 v584
        store_step with ih.eo__24str_5fflatten s82 v585 _ hinv82 h64 (hG.rem hrem) h_v585 as ⟨v586, s83, hinv83, h_v586⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 h_v583 dropping h_v585 v585
        step as ⟨e_v587, he_v587⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v587 (by rw [he_v587]; rfl) h_v583 h_v586 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v587, s84, hinv84, h_v587⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 dropping h_v583 h_v586 he_v587 e_v587 v583 v586
        store_step with ih.eo__24str_5fre_5fconsume_5frec s84 v576 v582 v587 _ _ _ hinv84 h64 (hG.rem hrem) h_v576 h_v582 h_v587 as ⟨v588, s85, hinv85, h_v588⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v576 h_v582 h_v587 v576 v582 v587
        store_step with ih.eo__24str_5fmembership_5fstr s85 v588 _ hinv85 h64 (hG.rem hrem) h_v588 as ⟨v589, s86, hinv86, h_v589⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v588 v588
        ite_done hinv86 hG with (eo_ite_false_rep _ hx_567 h_v589)
      · ite_branch hbv_567
        ite_stuck hinv68 hG with hx_567)
    store_step with h_ite_v590 as ⟨v590, s69, hinv69, h_v590⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_ite_v590 h_v566 hinv68 s68 v566
    step as ⟨e_v591, he_v591⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s69 e_v591 (by rw [he_v591]; rfl) h_v541 h_v590 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v591, s70, hinv70, h_v591⟩ growing hG carrying h_a0 h_v2 dropping h_v541 h_v590 he_v591 hinv69 e_v591 s69 v541 v590
    store_step with Store.literal_boolean_spec s70 true hinv70 h64 as ⟨v592, s71, hinv71, h_v592⟩ growing hG carrying h_a0 h_v2 h_v591 dropping hinv70 s70
    store_step with Store.literal_boolean_spec s71 true hinv71 h64 as ⟨v593, s72, hinv72, h_v593⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping hinv71 s71
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v594, s73, hinv73, h_v594⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping hinv72 s72
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v595, s74, hinv74, h_v595⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v594 dropping hinv73 s73
    step as ⟨e_v596, he_v596⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v596 (by rw [he_v596]; rfl) h_v595 h_a0 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v596, s75, hinv75, h_v596⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v594 dropping h_v595 he_v596 hinv74 e_v596 s74 v595
    store_step with ih.eo__24str_5fflatten s75 v596 _ hinv75 h64 (hG.rem hrem) h_v596 as ⟨v597, s76, hinv76, h_v597⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v594 dropping h_v596 hinv75 s75 v596
    step as ⟨e_v598, he_v598⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v598 (by rw [he_v598]; rfl) h_v594 h_v597 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v598, s77, hinv77, h_v598⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v594 h_v597 he_v598 hinv76 e_v598 s76 v594 v597
    store_step with Store.literal_boolean_spec s77 true hinv77 h64 as ⟨v599, s78, hinv78, h_v599⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 dropping hinv77 s77
    store_step with ih.eo__24re_5fflatten s78 v599 v2 _ _ hinv78 h64 (hG.rem hrem) h_v599 h_v2 as ⟨v600, s79, hinv79, h_v600⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 dropping h_v599 hinv78 s78 v599
    store_step with CtorSpec.eo_str_2eto_5fre.constant s79 hinv79 h64 as ⟨v601, s80, hinv80, h_v601⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v600 dropping hinv79 s79
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s80 _ _ rfl hinv80 h64 as ⟨v602, s81, hinv81, h_v602⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v600 h_v601 dropping hinv80 s80
    store_step with Store.apply_rep s81 v601 v602 _ _ hinv81 h64 h_v601 h_v602 (by ns_tac) (by ns_tac) as ⟨v603, s82, hinv82, h_v603⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v600 dropping h_v601 h_v602 hinv81 s81 v601 v602
    store_step with ih.eo__24re_5frev_5fmap_5frev s82 v600 v603 _ _ hinv82 h64 (hG.rem hrem) h_v600 h_v603 as ⟨v604, s83, hinv83, h_v604⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 dropping h_v600 h_v603 hinv82 s82 v600 v603
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v605, s84, hinv84, h_v605⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 dropping hinv83 s83
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v606, s85, hinv85, h_v606⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 h_v605 dropping hinv84 s84
    step as ⟨e_v607, he_v607⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v607 (by rw [he_v607]; rfl) h_v606 h_a0 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v607, s86, hinv86, h_v607⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 h_v605 dropping h_v606 he_v607 hinv85 e_v607 s85 v606
    store_step with ih.eo__24str_5fflatten s86 v607 _ hinv86 h64 (hG.rem hrem) h_v607 as ⟨v608, s87, hinv87, h_v608⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 h_v605 dropping h_v607 hinv86 s86 v607
    step as ⟨e_v609, he_v609⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v609 (by rw [he_v609]; rfl) h_v605 h_v608 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v609, s88, hinv88, h_v609⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 dropping h_v605 h_v608 he_v609 hinv87 e_v609 s87 v605 v608
    store_step with ih.eo__24str_5fre_5fconsume_5frec s88 v598 v604 v609 _ _ _ hinv88 h64 (hG.rem hrem) h_v598 h_v604 h_v609 as ⟨v610, s89, hinv89, h_v610⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v598 h_v604 h_v609 hinv88 s88 v598 v604 v609
    store_step with ih.eo__24str_5fmembership_5fre s89 v610 _ hinv89 h64 (hG.rem hrem) h_v610 as ⟨v611, s90, hinv90, h_v611⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v610 hinv89 s89 v610
    store_step with CtorSpec.eo_str_2eto_5fre.constant s90 hinv90 h64 as ⟨v612, s91, hinv91, h_v612⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v611 dropping hinv90 s90
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s91 _ _ rfl hinv91 h64 as ⟨v613, s92, hinv92, h_v613⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v611 h_v612 dropping hinv91 s91
    store_step with Store.apply_rep s92 v612 v613 _ _ hinv92 h64 h_v612 h_v613 (by ns_tac) (by ns_tac) as ⟨v614, s93, hinv93, h_v614⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v611 dropping h_v612 h_v613 hinv92 s92 v612 v613
    step as ⟨e_v615, he_v615⟩
    store_step with Store.builtin_spec_eq s93 e_v615 (by rw [he_v615]; rfl) h_v611 h_v614 hinv93 h64 as ⟨v615, s94, hinv94, h_v615⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v611 h_v614 he_v615 hinv93 e_v615 s93 v611 v614
    step as ⟨e_v616, he_v616⟩
    store_step with Store.builtin_spec_not s94 e_v616 (by rw [he_v616]; rfl) h_v615 hinv94 h64 as ⟨v616, s95, hinv95, h_v616⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v615 he_v616 hinv94 e_v616 s94 v615
    step as ⟨e_v617, he_v617⟩
    store_step with Store.builtin_spec_and s95 e_v617 (by rw [he_v617]; rfl) h_v593 h_v616 hinv95 h64 as ⟨v617, s96, hinv96, h_v617⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v593 h_v616 he_v617 hinv95 e_v617 s95 v593 v616
    have h_ite_v642 := case_0_eo__24str_5fre_5fconsume_ite_v642 n ih s96 v617 v2 a0 hinv96 h64 (hG.rem hrem) h_v617 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v642 as ⟨v642, s97, hinv97, h_v642⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_ite_v642 h_v617 hinv96 s96 v617
    store_step with ih.eo__24re_5fflatten s97 v592 v642 _ _ hinv97 h64 (hG.rem hrem) h_v592 h_v642 as ⟨v643, s98, hinv98, h_v643⟩ growing hG carrying h_a0 h_v2 h_v591 dropping h_v592 h_v642 hinv97 s97 v592 v642
    store_step with CtorSpec.eo_str_2eto_5fre.constant s98 hinv98 h64 as ⟨v644, s99, hinv99, h_v644⟩ growing hG carrying h_a0 h_v2 h_v591 h_v643 dropping hinv98 s98
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s99 _ _ rfl hinv99 h64 as ⟨v645, s100, hinv100, h_v645⟩ growing hG carrying h_a0 h_v2 h_v591 h_v643 h_v644 dropping hinv99 s99
    store_step with Store.apply_rep s100 v644 v645 _ _ hinv100 h64 h_v644 h_v645 (by ns_tac) (by ns_tac) as ⟨v646, s101, hinv101, h_v646⟩ growing hG carrying h_a0 h_v2 h_v591 h_v643 dropping h_v644 h_v645 hinv100 s100 v644 v645
    store_step with ih.eo__24re_5frev_5fmap_5frev s101 v643 v646 _ _ hinv101 h64 (hG.rem hrem) h_v643 h_v646 as ⟨v647, s102, hinv102, h_v647⟩ growing hG carrying h_a0 h_v2 h_v591 dropping h_v643 h_v646 hinv101 s101 v643 v646
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s102 hinv102 h64 as ⟨v648, s103, hinv103, h_v648⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 dropping hinv102 s102
    store_step with Store.literal_boolean_spec s103 true hinv103 h64 as ⟨v649, s104, hinv104, h_v649⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping hinv103 s103
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s104 hinv104 h64 as ⟨v650, s105, hinv105, h_v650⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping hinv104 s104
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v651, s106, hinv106, h_v651⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v650 dropping hinv105 s105
    step as ⟨e_v652, he_v652⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s106 e_v652 (by rw [he_v652]; rfl) h_v651 h_a0 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v652, s107, hinv107, h_v652⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v650 dropping h_v651 he_v652 hinv106 e_v652 s106 v651
    store_step with ih.eo__24str_5fflatten s107 v652 _ hinv107 h64 (hG.rem hrem) h_v652 as ⟨v653, s108, hinv108, h_v653⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v650 dropping h_v652 hinv107 s107 v652
    step as ⟨e_v654, he_v654⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s108 e_v654 (by rw [he_v654]; rfl) h_v650 h_v653 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v654, s109, hinv109, h_v654⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v650 h_v653 he_v654 hinv108 e_v654 s108 v650 v653
    store_step with Store.literal_boolean_spec s109 true hinv109 h64 as ⟨v655, s110, hinv110, h_v655⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 dropping hinv109 s109
    store_step with ih.eo__24re_5fflatten s110 v655 v2 _ _ hinv110 h64 (hG.rem hrem) h_v655 h_v2 as ⟨v656, s111, hinv111, h_v656⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 dropping h_v655 hinv110 s110 v655
    store_step with CtorSpec.eo_str_2eto_5fre.constant s111 hinv111 h64 as ⟨v657, s112, hinv112, h_v657⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v656 dropping hinv111 s111
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s112 _ _ rfl hinv112 h64 as ⟨v658, s113, hinv113, h_v658⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v656 h_v657 dropping hinv112 s112
    store_step with Store.apply_rep s113 v657 v658 _ _ hinv113 h64 h_v657 h_v658 (by ns_tac) (by ns_tac) as ⟨v659, s114, hinv114, h_v659⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v656 dropping h_v657 h_v658 hinv113 s113 v657 v658
    store_step with ih.eo__24re_5frev_5fmap_5frev s114 v656 v659 _ _ hinv114 h64 (hG.rem hrem) h_v656 h_v659 as ⟨v660, s115, hinv115, h_v660⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 dropping h_v656 h_v659 hinv114 s114 v656 v659
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s115 hinv115 h64 as ⟨v661, s116, hinv116, h_v661⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 dropping hinv115 s115
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v662, s117, hinv117, h_v662⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 h_v661 dropping hinv116 s116
    step as ⟨e_v663, he_v663⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v663 (by rw [he_v663]; rfl) h_v662 h_a0 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v663, s118, hinv118, h_v663⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 h_v661 dropping h_v662 he_v663 hinv117 e_v663 s117 v662
    store_step with ih.eo__24str_5fflatten s118 v663 _ hinv118 h64 (hG.rem hrem) h_v663 as ⟨v664, s119, hinv119, h_v664⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 h_v661 dropping h_v663 hinv118 s118 v663
    step as ⟨e_v665, he_v665⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v665 (by rw [he_v665]; rfl) h_v661 h_v664 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v665, s120, hinv120, h_v665⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 dropping h_v661 h_v664 he_v665 hinv119 e_v665 s119 v661 v664
    store_step with ih.eo__24str_5fre_5fconsume_5frec s120 v654 v660 v665 _ _ _ hinv120 h64 (hG.rem hrem) h_v654 h_v660 h_v665 as ⟨v666, s121, hinv121, h_v666⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v654 h_v660 h_v665 hinv120 s120 v654 v660 v665
    store_step with ih.eo__24str_5fmembership_5fre s121 v666 _ hinv121 h64 (hG.rem hrem) h_v666 as ⟨v667, s122, hinv122, h_v667⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v666 hinv121 s121 v666
    store_step with CtorSpec.eo_str_2eto_5fre.constant s122 hinv122 h64 as ⟨v668, s123, hinv123, h_v668⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v667 dropping hinv122 s122
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s123 _ _ rfl hinv123 h64 as ⟨v669, s124, hinv124, h_v669⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v667 h_v668 dropping hinv123 s123
    store_step with Store.apply_rep s124 v668 v669 _ _ hinv124 h64 h_v668 h_v669 (by ns_tac) (by ns_tac) as ⟨v670, s125, hinv125, h_v670⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v667 dropping h_v668 h_v669 hinv124 s124 v668 v669
    step as ⟨e_v671, he_v671⟩
    store_step with Store.builtin_spec_eq s125 e_v671 (by rw [he_v671]; rfl) h_v667 h_v670 hinv125 h64 as ⟨v671, s126, hinv126, h_v671⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v667 h_v670 he_v671 hinv125 e_v671 s125 v667 v670
    step as ⟨e_v672, he_v672⟩
    store_step with Store.builtin_spec_not s126 e_v672 (by rw [he_v672]; rfl) h_v671 hinv126 h64 as ⟨v672, s127, hinv127, h_v672⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v671 he_v672 hinv126 e_v672 s126 v671
    step as ⟨e_v673, he_v673⟩
    store_step with Store.builtin_spec_and s127 e_v673 (by rw [he_v673]; rfl) h_v649 h_v672 hinv127 h64 as ⟨v673, s128, hinv128, h_v673⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v649 h_v672 he_v673 hinv127 e_v673 s127 v649 v672
    have h_ite_v697 := (show if_47_eo__24str_5fre_5fconsume s128 v673 a0 v2 ⦃ r s' => s'.Inv ∧ s128.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_47_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s128
      rcases Store.boolean_value_term h_v673 with ⟨hx_674, hbv_674⟩ | ⟨hx_674, hbv_674⟩ | ⟨hx_674, hbv_674⟩
      · ite_branch hbv_674
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s128 hinv128 h64 as ⟨v674, s129, hinv129, h_v674⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v673 v673
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s129 hinv129 h64 as ⟨v675, s130, hinv130, h_v675⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v674 dropping
        step as ⟨e_v676, he_v676⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s130 e_v676 (by rw [he_v676]; rfl) h_v675 h_a0 hinv130 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v676, s131, hinv131, h_v676⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v674 dropping h_v675 he_v676 e_v676 v675
        store_step with ih.eo__24str_5fflatten s131 v676 _ hinv131 h64 (hG.rem hrem) h_v676 as ⟨v677, s132, hinv132, h_v677⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v674 dropping h_v676 v676
        step as ⟨e_v678, he_v678⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s132 e_v678 (by rw [he_v678]; rfl) h_v674 h_v677 hinv132 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v678, s133, hinv133, h_v678⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v674 h_v677 he_v678 e_v678 v674 v677
        ite_done hinv133 hG with (eo_ite_true_rep _ hx_674 h_v678)
      · ite_branch hbv_674
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s128 hinv128 h64 as ⟨v679, s129, hinv129, h_v679⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v673 v673
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s129 hinv129 h64 as ⟨v680, s130, hinv130, h_v680⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v679 dropping
        step as ⟨e_v681, he_v681⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s130 e_v681 (by rw [he_v681]; rfl) h_v680 h_a0 hinv130 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v681, s131, hinv131, h_v681⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v679 dropping h_v680 he_v681 e_v681 v680
        store_step with ih.eo__24str_5fflatten s131 v681 _ hinv131 h64 (hG.rem hrem) h_v681 as ⟨v682, s132, hinv132, h_v682⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v679 dropping h_v681 v681
        step as ⟨e_v683, he_v683⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s132 e_v683 (by rw [he_v683]; rfl) h_v679 h_v682 hinv132 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v683, s133, hinv133, h_v683⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v679 h_v682 he_v683 e_v683 v679 v682
        store_step with Store.literal_boolean_spec s133 true hinv133 h64 as ⟨v684, s134, hinv134, h_v684⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 dropping
        store_step with ih.eo__24re_5fflatten s134 v684 v2 _ _ hinv134 h64 (hG.rem hrem) h_v684 h_v2 as ⟨v685, s135, hinv135, h_v685⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 dropping h_v684 v684
        store_step with CtorSpec.eo_str_2eto_5fre.constant s135 hinv135 h64 as ⟨v686, s136, hinv136, h_v686⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v685 dropping hinv135 s135
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s136 _ _ rfl hinv136 h64 as ⟨v687, s137, hinv137, h_v687⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v685 h_v686 dropping hinv136 s136
        store_step with Store.apply_rep s137 v686 v687 _ _ hinv137 h64 h_v686 h_v687 (by ns_tac) (by ns_tac) as ⟨v688, s138, hinv138, h_v688⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v685 dropping h_v686 h_v687 hinv137 s137 v686 v687
        store_step with ih.eo__24re_5frev_5fmap_5frev s138 v685 v688 _ _ hinv138 h64 (hG.rem hrem) h_v685 h_v688 as ⟨v689, s139, hinv139, h_v689⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 dropping h_v685 h_v688 hinv138 s138 v685 v688
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v690, s140, hinv140, h_v690⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 dropping hinv139 s139
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v691, s141, hinv141, h_v691⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 h_v690 dropping hinv140 s140
        step as ⟨e_v692, he_v692⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v692 (by rw [he_v692]; rfl) h_v691 h_a0 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v692, s142, hinv142, h_v692⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 h_v690 dropping h_v691 he_v692 hinv141 e_v692 s141 v691
        store_step with ih.eo__24str_5fflatten s142 v692 _ hinv142 h64 (hG.rem hrem) h_v692 as ⟨v693, s143, hinv143, h_v693⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 h_v690 dropping h_v692 hinv142 s142 v692
        step as ⟨e_v694, he_v694⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v694 (by rw [he_v694]; rfl) h_v690 h_v693 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v694, s144, hinv144, h_v694⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 dropping h_v690 h_v693 he_v694 hinv143 e_v694 s143 v690 v693
        store_step with ih.eo__24str_5fre_5fconsume_5frec s144 v683 v689 v694 _ _ _ hinv144 h64 (hG.rem hrem) h_v683 h_v689 h_v694 as ⟨v695, s145, hinv145, h_v695⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v683 h_v689 h_v694 hinv144 s144 v683 v689 v694
        store_step with ih.eo__24str_5fmembership_5fstr s145 v695 _ hinv145 h64 (hG.rem hrem) h_v695 as ⟨v696, s146, hinv146, h_v696⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v695 hinv145 s145 v695
        ite_done hinv146 hG with (eo_ite_false_rep _ hx_674 h_v696)
      · ite_branch hbv_674
        ite_stuck hinv128 hG with hx_674)
    store_step with h_ite_v697 as ⟨v697, s129, hinv129, h_v697⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_ite_v697 h_v673 hinv128 s128 v673
    step as ⟨e_v698, he_v698⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s129 e_v698 (by rw [he_v698]; rfl) h_v648 h_v697 hinv129 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v698, s130, hinv130, h_v698⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 dropping h_v648 h_v697 he_v698 hinv129 e_v698 s129 v648 v697
    store_step with ih.eo__24str_5fre_5fconsume_5frec s130 v591 v647 v698 _ _ _ hinv130 h64 (hG.rem hrem) h_v591 h_v647 h_v698 as ⟨v699, s131, hinv131, h_v699⟩ growing hG carrying h_a0 h_v2 dropping h_v591 h_v647 h_v698 hinv130 s130 v591 v647 v698
    store_step with Store.literal_boolean_spec s131 false hinv131 h64 as ⟨v700, s132, hinv132, h_v700⟩ growing hG carrying h_a0 h_v2 h_v699 dropping hinv131 s131
    step as ⟨e_v701, he_v701⟩
    store_step with Store.builtin_spec_eq s132 e_v701 (by rw [he_v701]; rfl) h_v699 h_v700 hinv132 h64 as ⟨v701, s133, hinv133, h_v701⟩ growing hG carrying h_a0 h_v2 dropping h_v699 h_v700 he_v701 hinv132 e_v701 s132 v699 v700
    have h_ite_v1033 := case_0_eo__24str_5fre_5fconsume_ite_v1033 n ih s133 v701 a0 v2 hinv133 h64 (hG.rem hrem) h_v701 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1033 as ⟨v1033, s134, hinv134, h_v1033⟩ growing hG carrying dropping h_a0 h_ite_v1033 h_v2 h_v701 hinv133 s133 v2 v701
    ite_done hinv134 hG with (eo_ite_false_rep _ hx_540 h_v1033)
  · ite_branch hbv_540
    ite_stuck hinv42 hG with hx_540

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1161 (n : Nat) (ih : Specs n) (s121 : Store) (v1136 v2 a0 : Term) {x_v1136 x_v2 x_a0 : Eo.Term}
    (hinv121 : s121.Inv) (h64 : Platform64) (hrem : s121.remaining ≤ n) (h_v1136 : Represents.rep s121 v1136 x_v1136) (h_v2 : Represents.rep s121 v2 x_v2) (h_a0 : Represents.rep s121 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_87_eo__24str_5fre_5fconsume s121 v1136 v2 a0 ⦃ r s' => s'.Inv ∧ s121.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1136 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_87_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s121
  rcases Store.boolean_value_term h_v1136 with ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩
  · ite_branch hbv_1137
    store_step with Store.literal_boolean_spec s121 true hinv121 h64 as ⟨v1137, s122, hinv122, h_v1137⟩ growing hG carrying h_a0 h_v2 dropping h_v1136
    store_step with ih.eo__24re_5fflatten s122 v1137 v2 _ _ hinv122 h64 (hG.rem hrem) h_v1137 h_v2 as ⟨v1138, s123, hinv123, h_v1138⟩ growing hG carrying h_a0 h_v2 dropping h_v1137 v1137
    store_step with CtorSpec.eo_str_2eto_5fre.constant s123 hinv123 h64 as ⟨v1139, s124, hinv124, h_v1139⟩ growing hG carrying h_a0 h_v2 h_v1138 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s124 _ _ rfl hinv124 h64 as ⟨v1140, s125, hinv125, h_v1140⟩ growing hG carrying h_a0 h_v2 h_v1138 h_v1139 dropping
    store_step with Store.apply_rep s125 v1139 v1140 _ _ hinv125 h64 h_v1139 h_v1140 (by ns_tac) (by ns_tac) as ⟨v1141, s126, hinv126, h_v1141⟩ growing hG carrying h_a0 h_v2 h_v1138 dropping h_v1139 h_v1140 v1139 v1140
    store_step with ih.eo__24re_5frev_5fmap_5frev s126 v1138 v1141 _ _ hinv126 h64 (hG.rem hrem) h_v1138 h_v1141 as ⟨v1142, s127, hinv127, h_v1142⟩ growing hG carrying h_a0 h_v2 dropping h_v1138 h_v1141 v1138 v1141
    ite_done hinv127 hG with (eo_ite_true_rep _ hx_1137 h_v1142)
  · ite_branch hbv_1137
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s121 hinv121 h64 as ⟨v1143, s122, hinv122, h_v1143⟩ growing hG carrying h_a0 h_v2 dropping h_v1136
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s122 hinv122 h64 as ⟨v1144, s123, hinv123, h_v1144⟩ growing hG carrying h_a0 h_v2 h_v1143 dropping hinv122 s122
    step as ⟨e_v1145, he_v1145⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s123 e_v1145 (by rw [he_v1145]; rfl) h_v1144 h_a0 hinv123 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1145, s124, hinv124, h_v1145⟩ growing hG carrying h_a0 h_v2 h_v1143 dropping h_v1144 he_v1145 hinv123 e_v1145 s123 v1144
    store_step with ih.eo__24str_5fflatten s124 v1145 _ hinv124 h64 (hG.rem hrem) h_v1145 as ⟨v1146, s125, hinv125, h_v1146⟩ growing hG carrying h_a0 h_v2 h_v1143 dropping h_v1145 hinv124 s124 v1145
    step as ⟨e_v1147, he_v1147⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s125 e_v1147 (by rw [he_v1147]; rfl) h_v1143 h_v1146 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1147, s126, hinv126, h_v1147⟩ growing hG carrying h_a0 h_v2 dropping h_v1143 h_v1146 he_v1147 hinv125 e_v1147 s125 v1143 v1146
    store_step with Store.literal_boolean_spec s126 true hinv126 h64 as ⟨v1148, s127, hinv127, h_v1148⟩ growing hG carrying h_a0 h_v2 h_v1147 dropping hinv126 s126
    store_step with ih.eo__24re_5fflatten s127 v1148 v2 _ _ hinv127 h64 (hG.rem hrem) h_v1148 h_v2 as ⟨v1149, s128, hinv128, h_v1149⟩ growing hG carrying h_a0 h_v1147 dropping h_v1148 h_v2 hinv127 s127 v1148 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s128 hinv128 h64 as ⟨v1150, s129, hinv129, h_v1150⟩ growing hG carrying h_a0 h_v1147 h_v1149 dropping hinv128 s128
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s129 _ _ rfl hinv129 h64 as ⟨v1151, s130, hinv130, h_v1151⟩ growing hG carrying h_a0 h_v1147 h_v1149 h_v1150 dropping hinv129 s129
    store_step with Store.apply_rep s130 v1150 v1151 _ _ hinv130 h64 h_v1150 h_v1151 (by ns_tac) (by ns_tac) as ⟨v1152, s131, hinv131, h_v1152⟩ growing hG carrying h_a0 h_v1147 h_v1149 dropping h_v1150 h_v1151 hinv130 s130 v1150 v1151
    store_step with ih.eo__24re_5frev_5fmap_5frev s131 v1149 v1152 _ _ hinv131 h64 (hG.rem hrem) h_v1149 h_v1152 as ⟨v1153, s132, hinv132, h_v1153⟩ growing hG carrying h_a0 h_v1147 dropping h_v1149 h_v1152 hinv131 s131 v1149 v1152
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s132 hinv132 h64 as ⟨v1154, s133, hinv133, h_v1154⟩ growing hG carrying h_a0 h_v1147 h_v1153 dropping hinv132 s132
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s133 hinv133 h64 as ⟨v1155, s134, hinv134, h_v1155⟩ growing hG carrying h_a0 h_v1147 h_v1153 h_v1154 dropping hinv133 s133
    step as ⟨e_v1156, he_v1156⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s134 e_v1156 (by rw [he_v1156]; rfl) h_v1155 h_a0 hinv134 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1156, s135, hinv135, h_v1156⟩ growing hG carrying h_v1147 h_v1153 h_v1154 dropping h_a0 h_v1155 he_v1156 hinv134 e_v1156 s134 v1155
    store_step with ih.eo__24str_5fflatten s135 v1156 _ hinv135 h64 (hG.rem hrem) h_v1156 as ⟨v1157, s136, hinv136, h_v1157⟩ growing hG carrying h_v1147 h_v1153 h_v1154 dropping h_v1156 hinv135 s135 v1156
    step as ⟨e_v1158, he_v1158⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s136 e_v1158 (by rw [he_v1158]; rfl) h_v1154 h_v1157 hinv136 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1158, s137, hinv137, h_v1158⟩ growing hG carrying h_v1147 h_v1153 dropping h_v1154 h_v1157 he_v1158 hinv136 e_v1158 s136 v1154 v1157
    store_step with ih.eo__24str_5fre_5fconsume_5frec s137 v1147 v1153 v1158 _ _ _ hinv137 h64 (hG.rem hrem) h_v1147 h_v1153 h_v1158 as ⟨v1159, s138, hinv138, h_v1159⟩ growing hG carrying dropping h_v1147 h_v1153 h_v1158 hinv137 s137 v1147 v1153 v1158
    store_step with ih.eo__24str_5fmembership_5fre s138 v1159 _ hinv138 h64 (hG.rem hrem) h_v1159 as ⟨v1160, s139, hinv139, h_v1160⟩ growing hG carrying dropping h_v1159 hinv138 s138 v1159
    ite_done hinv139 hG with (eo_ite_false_rep _ hx_1137 h_v1160)
  · ite_branch hbv_1137
    ite_stuck hinv121 hG with hx_1137

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1273 (n : Nat) (ih : Specs n) (s186 : Store) (v1249 a0 v2 : Term) {x_v1249 x_a0 x_v2 : Eo.Term}
    (hinv186 : s186.Inv) (h64 : Platform64) (hrem : s186.remaining ≤ n) (h_v1249 : Represents.rep s186 v1249 x_v1249) (h_a0 : Represents.rep s186 a0 x_a0) (h_v2 : Represents.rep s186 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_91_eo__24str_5fre_5fconsume s186 v1249 a0 v2 ⦃ r s' => s'.Inv ∧ s186.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1249 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_91_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s186
  rcases Store.boolean_value_term h_v1249 with ⟨hx_1250, hbv_1250⟩ | ⟨hx_1250, hbv_1250⟩ | ⟨hx_1250, hbv_1250⟩
  · ite_branch hbv_1250
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s186 hinv186 h64 as ⟨v1250, s187, hinv187, h_v1250⟩ growing hG carrying h_a0 h_v2 dropping h_v1249
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s187 hinv187 h64 as ⟨v1251, s188, hinv188, h_v1251⟩ growing hG carrying h_a0 h_v2 h_v1250 dropping
    step as ⟨e_v1252, he_v1252⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s188 e_v1252 (by rw [he_v1252]; rfl) h_v1251 h_a0 hinv188 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1252, s189, hinv189, h_v1252⟩ growing hG carrying h_a0 h_v2 h_v1250 dropping h_v1251 he_v1252 e_v1252 v1251
    store_step with ih.eo__24str_5fflatten s189 v1252 _ hinv189 h64 (hG.rem hrem) h_v1252 as ⟨v1253, s190, hinv190, h_v1253⟩ growing hG carrying h_a0 h_v2 h_v1250 dropping h_v1252 v1252
    step as ⟨e_v1254, he_v1254⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s190 e_v1254 (by rw [he_v1254]; rfl) h_v1250 h_v1253 hinv190 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1254, s191, hinv191, h_v1254⟩ growing hG carrying h_a0 h_v2 dropping h_v1250 h_v1253 he_v1254 e_v1254 v1250 v1253
    ite_done hinv191 hG with (eo_ite_true_rep _ hx_1250 h_v1254)
  · ite_branch hbv_1250
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s186 hinv186 h64 as ⟨v1255, s187, hinv187, h_v1255⟩ growing hG carrying h_a0 h_v2 dropping h_v1249
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s187 hinv187 h64 as ⟨v1256, s188, hinv188, h_v1256⟩ growing hG carrying h_a0 h_v2 h_v1255 dropping hinv187 s187
    step as ⟨e_v1257, he_v1257⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s188 e_v1257 (by rw [he_v1257]; rfl) h_v1256 h_a0 hinv188 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1257, s189, hinv189, h_v1257⟩ growing hG carrying h_a0 h_v2 h_v1255 dropping h_v1256 he_v1257 hinv188 e_v1257 s188 v1256
    store_step with ih.eo__24str_5fflatten s189 v1257 _ hinv189 h64 (hG.rem hrem) h_v1257 as ⟨v1258, s190, hinv190, h_v1258⟩ growing hG carrying h_a0 h_v2 h_v1255 dropping h_v1257 hinv189 s189 v1257
    step as ⟨e_v1259, he_v1259⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s190 e_v1259 (by rw [he_v1259]; rfl) h_v1255 h_v1258 hinv190 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1259, s191, hinv191, h_v1259⟩ growing hG carrying h_a0 h_v2 dropping h_v1255 h_v1258 he_v1259 hinv190 e_v1259 s190 v1255 v1258
    store_step with Store.literal_boolean_spec s191 true hinv191 h64 as ⟨v1260, s192, hinv192, h_v1260⟩ growing hG carrying h_a0 h_v2 h_v1259 dropping hinv191 s191
    store_step with ih.eo__24re_5fflatten s192 v1260 v2 _ _ hinv192 h64 (hG.rem hrem) h_v1260 h_v2 as ⟨v1261, s193, hinv193, h_v1261⟩ growing hG carrying h_a0 h_v1259 dropping h_v1260 h_v2 hinv192 s192 v1260 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s193 hinv193 h64 as ⟨v1262, s194, hinv194, h_v1262⟩ growing hG carrying h_a0 h_v1259 h_v1261 dropping hinv193 s193
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s194 _ _ rfl hinv194 h64 as ⟨v1263, s195, hinv195, h_v1263⟩ growing hG carrying h_a0 h_v1259 h_v1261 h_v1262 dropping hinv194 s194
    store_step with Store.apply_rep s195 v1262 v1263 _ _ hinv195 h64 h_v1262 h_v1263 (by ns_tac) (by ns_tac) as ⟨v1264, s196, hinv196, h_v1264⟩ growing hG carrying h_a0 h_v1259 h_v1261 dropping h_v1262 h_v1263 hinv195 s195 v1262 v1263
    store_step with ih.eo__24re_5frev_5fmap_5frev s196 v1261 v1264 _ _ hinv196 h64 (hG.rem hrem) h_v1261 h_v1264 as ⟨v1265, s197, hinv197, h_v1265⟩ growing hG carrying h_a0 h_v1259 dropping h_v1261 h_v1264 hinv196 s196 v1261 v1264
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s197 hinv197 h64 as ⟨v1266, s198, hinv198, h_v1266⟩ growing hG carrying h_a0 h_v1259 h_v1265 dropping hinv197 s197
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s198 hinv198 h64 as ⟨v1267, s199, hinv199, h_v1267⟩ growing hG carrying h_a0 h_v1259 h_v1265 h_v1266 dropping hinv198 s198
    step as ⟨e_v1268, he_v1268⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s199 e_v1268 (by rw [he_v1268]; rfl) h_v1267 h_a0 hinv199 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1268, s200, hinv200, h_v1268⟩ growing hG carrying h_v1259 h_v1265 h_v1266 dropping h_a0 h_v1267 he_v1268 hinv199 e_v1268 s199 v1267
    store_step with ih.eo__24str_5fflatten s200 v1268 _ hinv200 h64 (hG.rem hrem) h_v1268 as ⟨v1269, s201, hinv201, h_v1269⟩ growing hG carrying h_v1259 h_v1265 h_v1266 dropping h_v1268 hinv200 s200 v1268
    step as ⟨e_v1270, he_v1270⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s201 e_v1270 (by rw [he_v1270]; rfl) h_v1266 h_v1269 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1270, s202, hinv202, h_v1270⟩ growing hG carrying h_v1259 h_v1265 dropping h_v1266 h_v1269 he_v1270 hinv201 e_v1270 s201 v1266 v1269
    store_step with ih.eo__24str_5fre_5fconsume_5frec s202 v1259 v1265 v1270 _ _ _ hinv202 h64 (hG.rem hrem) h_v1259 h_v1265 h_v1270 as ⟨v1271, s203, hinv203, h_v1271⟩ growing hG carrying dropping h_v1259 h_v1265 h_v1270 hinv202 s202 v1259 v1265 v1270
    store_step with ih.eo__24str_5fmembership_5fstr s203 v1271 _ hinv203 h64 (hG.rem hrem) h_v1271 as ⟨v1272, s204, hinv204, h_v1272⟩ growing hG carrying dropping h_v1271 hinv203 s203 v1271
    ite_done hinv204 hG with (eo_ite_false_rep _ hx_1250 h_v1272)
  · ite_branch hbv_1250
    ite_stuck hinv186 hG with hx_1250

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1325 (n : Nat) (ih : Specs n) (s214 : Store) (v1300 v2 a0 : Term) {x_v1300 x_v2 x_a0 : Eo.Term}
    (hinv214 : s214.Inv) (h64 : Platform64) (hrem : s214.remaining ≤ n) (h_v1300 : Represents.rep s214 v1300 x_v1300) (h_v2 : Represents.rep s214 v2 x_v2) (h_a0 : Represents.rep s214 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_93_eo__24str_5fre_5fconsume s214 v1300 v2 a0 ⦃ r s' => s'.Inv ∧ s214.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1300 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_93_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s214
  rcases Store.boolean_value_term h_v1300 with ⟨hx_1301, hbv_1301⟩ | ⟨hx_1301, hbv_1301⟩ | ⟨hx_1301, hbv_1301⟩
  · ite_branch hbv_1301
    store_step with Store.literal_boolean_spec s214 true hinv214 h64 as ⟨v1301, s215, hinv215, h_v1301⟩ growing hG carrying h_a0 h_v2 dropping h_v1300
    store_step with ih.eo__24re_5fflatten s215 v1301 v2 _ _ hinv215 h64 (hG.rem hrem) h_v1301 h_v2 as ⟨v1302, s216, hinv216, h_v1302⟩ growing hG carrying h_a0 h_v2 dropping h_v1301 v1301
    store_step with CtorSpec.eo_str_2eto_5fre.constant s216 hinv216 h64 as ⟨v1303, s217, hinv217, h_v1303⟩ growing hG carrying h_a0 h_v2 h_v1302 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s217 _ _ rfl hinv217 h64 as ⟨v1304, s218, hinv218, h_v1304⟩ growing hG carrying h_a0 h_v2 h_v1302 h_v1303 dropping
    store_step with Store.apply_rep s218 v1303 v1304 _ _ hinv218 h64 h_v1303 h_v1304 (by ns_tac) (by ns_tac) as ⟨v1305, s219, hinv219, h_v1305⟩ growing hG carrying h_a0 h_v2 h_v1302 dropping h_v1303 h_v1304 v1303 v1304
    store_step with ih.eo__24re_5frev_5fmap_5frev s219 v1302 v1305 _ _ hinv219 h64 (hG.rem hrem) h_v1302 h_v1305 as ⟨v1306, s220, hinv220, h_v1306⟩ growing hG carrying h_a0 h_v2 dropping h_v1302 h_v1305 v1302 v1305
    ite_done hinv220 hG with (eo_ite_true_rep _ hx_1301 h_v1306)
  · ite_branch hbv_1301
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s214 hinv214 h64 as ⟨v1307, s215, hinv215, h_v1307⟩ growing hG carrying h_a0 h_v2 dropping h_v1300
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s215 hinv215 h64 as ⟨v1308, s216, hinv216, h_v1308⟩ growing hG carrying h_a0 h_v2 h_v1307 dropping hinv215 s215
    step as ⟨e_v1309, he_v1309⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s216 e_v1309 (by rw [he_v1309]; rfl) h_v1308 h_a0 hinv216 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1309, s217, hinv217, h_v1309⟩ growing hG carrying h_a0 h_v2 h_v1307 dropping h_v1308 he_v1309 hinv216 e_v1309 s216 v1308
    store_step with ih.eo__24str_5fflatten s217 v1309 _ hinv217 h64 (hG.rem hrem) h_v1309 as ⟨v1310, s218, hinv218, h_v1310⟩ growing hG carrying h_a0 h_v2 h_v1307 dropping h_v1309 hinv217 s217 v1309
    step as ⟨e_v1311, he_v1311⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s218 e_v1311 (by rw [he_v1311]; rfl) h_v1307 h_v1310 hinv218 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1311, s219, hinv219, h_v1311⟩ growing hG carrying h_a0 h_v2 dropping h_v1307 h_v1310 he_v1311 hinv218 e_v1311 s218 v1307 v1310
    store_step with Store.literal_boolean_spec s219 true hinv219 h64 as ⟨v1312, s220, hinv220, h_v1312⟩ growing hG carrying h_a0 h_v2 h_v1311 dropping hinv219 s219
    store_step with ih.eo__24re_5fflatten s220 v1312 v2 _ _ hinv220 h64 (hG.rem hrem) h_v1312 h_v2 as ⟨v1313, s221, hinv221, h_v1313⟩ growing hG carrying h_a0 h_v1311 dropping h_v1312 h_v2 hinv220 s220 v1312 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s221 hinv221 h64 as ⟨v1314, s222, hinv222, h_v1314⟩ growing hG carrying h_a0 h_v1311 h_v1313 dropping hinv221 s221
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s222 _ _ rfl hinv222 h64 as ⟨v1315, s223, hinv223, h_v1315⟩ growing hG carrying h_a0 h_v1311 h_v1313 h_v1314 dropping hinv222 s222
    store_step with Store.apply_rep s223 v1314 v1315 _ _ hinv223 h64 h_v1314 h_v1315 (by ns_tac) (by ns_tac) as ⟨v1316, s224, hinv224, h_v1316⟩ growing hG carrying h_a0 h_v1311 h_v1313 dropping h_v1314 h_v1315 hinv223 s223 v1314 v1315
    store_step with ih.eo__24re_5frev_5fmap_5frev s224 v1313 v1316 _ _ hinv224 h64 (hG.rem hrem) h_v1313 h_v1316 as ⟨v1317, s225, hinv225, h_v1317⟩ growing hG carrying h_a0 h_v1311 dropping h_v1313 h_v1316 hinv224 s224 v1313 v1316
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s225 hinv225 h64 as ⟨v1318, s226, hinv226, h_v1318⟩ growing hG carrying h_a0 h_v1311 h_v1317 dropping hinv225 s225
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s226 hinv226 h64 as ⟨v1319, s227, hinv227, h_v1319⟩ growing hG carrying h_a0 h_v1311 h_v1317 h_v1318 dropping hinv226 s226
    step as ⟨e_v1320, he_v1320⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s227 e_v1320 (by rw [he_v1320]; rfl) h_v1319 h_a0 hinv227 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1320, s228, hinv228, h_v1320⟩ growing hG carrying h_v1311 h_v1317 h_v1318 dropping h_a0 h_v1319 he_v1320 hinv227 e_v1320 s227 v1319
    store_step with ih.eo__24str_5fflatten s228 v1320 _ hinv228 h64 (hG.rem hrem) h_v1320 as ⟨v1321, s229, hinv229, h_v1321⟩ growing hG carrying h_v1311 h_v1317 h_v1318 dropping h_v1320 hinv228 s228 v1320
    step as ⟨e_v1322, he_v1322⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s229 e_v1322 (by rw [he_v1322]; rfl) h_v1318 h_v1321 hinv229 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1322, s230, hinv230, h_v1322⟩ growing hG carrying h_v1311 h_v1317 dropping h_v1318 h_v1321 he_v1322 hinv229 e_v1322 s229 v1318 v1321
    store_step with ih.eo__24str_5fre_5fconsume_5frec s230 v1311 v1317 v1322 _ _ _ hinv230 h64 (hG.rem hrem) h_v1311 h_v1317 h_v1322 as ⟨v1323, s231, hinv231, h_v1323⟩ growing hG carrying dropping h_v1311 h_v1317 h_v1322 hinv230 s230 v1311 v1317 v1322
    store_step with ih.eo__24str_5fmembership_5fre s231 v1323 _ hinv231 h64 (hG.rem hrem) h_v1323 as ⟨v1324, s232, hinv232, h_v1324⟩ growing hG carrying dropping h_v1323 hinv231 s231 v1323
    ite_done hinv232 hG with (eo_ite_false_rep _ hx_1301 h_v1324)
  · ite_branch hbv_1301
    ite_stuck hinv214 hG with hx_1301

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1380 (n : Nat) (ih : Specs n) (s246 : Store) (v1356 a0 v2 : Term) {x_v1356 x_a0 x_v2 : Eo.Term}
    (hinv246 : s246.Inv) (h64 : Platform64) (hrem : s246.remaining ≤ n) (h_v1356 : Represents.rep s246 v1356 x_v1356) (h_a0 : Represents.rep s246 a0 x_a0) (h_v2 : Represents.rep s246 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_95_eo__24str_5fre_5fconsume s246 v1356 a0 v2 ⦃ r s' => s'.Inv ∧ s246.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1356 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_95_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s246
  rcases Store.boolean_value_term h_v1356 with ⟨hx_1357, hbv_1357⟩ | ⟨hx_1357, hbv_1357⟩ | ⟨hx_1357, hbv_1357⟩
  · ite_branch hbv_1357
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s246 hinv246 h64 as ⟨v1357, s247, hinv247, h_v1357⟩ growing hG carrying h_a0 h_v2 dropping h_v1356
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s247 hinv247 h64 as ⟨v1358, s248, hinv248, h_v1358⟩ growing hG carrying h_a0 h_v2 h_v1357 dropping
    step as ⟨e_v1359, he_v1359⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s248 e_v1359 (by rw [he_v1359]; rfl) h_v1358 h_a0 hinv248 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1359, s249, hinv249, h_v1359⟩ growing hG carrying h_a0 h_v2 h_v1357 dropping h_v1358 he_v1359 e_v1359 v1358
    store_step with ih.eo__24str_5fflatten s249 v1359 _ hinv249 h64 (hG.rem hrem) h_v1359 as ⟨v1360, s250, hinv250, h_v1360⟩ growing hG carrying h_a0 h_v2 h_v1357 dropping h_v1359 v1359
    step as ⟨e_v1361, he_v1361⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s250 e_v1361 (by rw [he_v1361]; rfl) h_v1357 h_v1360 hinv250 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1361, s251, hinv251, h_v1361⟩ growing hG carrying h_a0 h_v2 dropping h_v1357 h_v1360 he_v1361 e_v1361 v1357 v1360
    ite_done hinv251 hG with (eo_ite_true_rep _ hx_1357 h_v1361)
  · ite_branch hbv_1357
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s246 hinv246 h64 as ⟨v1362, s247, hinv247, h_v1362⟩ growing hG carrying h_a0 h_v2 dropping h_v1356
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s247 hinv247 h64 as ⟨v1363, s248, hinv248, h_v1363⟩ growing hG carrying h_a0 h_v2 h_v1362 dropping hinv247 s247
    step as ⟨e_v1364, he_v1364⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s248 e_v1364 (by rw [he_v1364]; rfl) h_v1363 h_a0 hinv248 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1364, s249, hinv249, h_v1364⟩ growing hG carrying h_a0 h_v2 h_v1362 dropping h_v1363 he_v1364 hinv248 e_v1364 s248 v1363
    store_step with ih.eo__24str_5fflatten s249 v1364 _ hinv249 h64 (hG.rem hrem) h_v1364 as ⟨v1365, s250, hinv250, h_v1365⟩ growing hG carrying h_a0 h_v2 h_v1362 dropping h_v1364 hinv249 s249 v1364
    step as ⟨e_v1366, he_v1366⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s250 e_v1366 (by rw [he_v1366]; rfl) h_v1362 h_v1365 hinv250 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1366, s251, hinv251, h_v1366⟩ growing hG carrying h_a0 h_v2 dropping h_v1362 h_v1365 he_v1366 hinv250 e_v1366 s250 v1362 v1365
    store_step with Store.literal_boolean_spec s251 true hinv251 h64 as ⟨v1367, s252, hinv252, h_v1367⟩ growing hG carrying h_a0 h_v2 h_v1366 dropping hinv251 s251
    store_step with ih.eo__24re_5fflatten s252 v1367 v2 _ _ hinv252 h64 (hG.rem hrem) h_v1367 h_v2 as ⟨v1368, s253, hinv253, h_v1368⟩ growing hG carrying h_a0 h_v1366 dropping h_v1367 h_v2 hinv252 s252 v1367 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s253 hinv253 h64 as ⟨v1369, s254, hinv254, h_v1369⟩ growing hG carrying h_a0 h_v1366 h_v1368 dropping hinv253 s253
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s254 _ _ rfl hinv254 h64 as ⟨v1370, s255, hinv255, h_v1370⟩ growing hG carrying h_a0 h_v1366 h_v1368 h_v1369 dropping hinv254 s254
    store_step with Store.apply_rep s255 v1369 v1370 _ _ hinv255 h64 h_v1369 h_v1370 (by ns_tac) (by ns_tac) as ⟨v1371, s256, hinv256, h_v1371⟩ growing hG carrying h_a0 h_v1366 h_v1368 dropping h_v1369 h_v1370 hinv255 s255 v1369 v1370
    store_step with ih.eo__24re_5frev_5fmap_5frev s256 v1368 v1371 _ _ hinv256 h64 (hG.rem hrem) h_v1368 h_v1371 as ⟨v1372, s257, hinv257, h_v1372⟩ growing hG carrying h_a0 h_v1366 dropping h_v1368 h_v1371 hinv256 s256 v1368 v1371
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s257 hinv257 h64 as ⟨v1373, s258, hinv258, h_v1373⟩ growing hG carrying h_a0 h_v1366 h_v1372 dropping hinv257 s257
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s258 hinv258 h64 as ⟨v1374, s259, hinv259, h_v1374⟩ growing hG carrying h_a0 h_v1366 h_v1372 h_v1373 dropping hinv258 s258
    step as ⟨e_v1375, he_v1375⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s259 e_v1375 (by rw [he_v1375]; rfl) h_v1374 h_a0 hinv259 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1375, s260, hinv260, h_v1375⟩ growing hG carrying h_v1366 h_v1372 h_v1373 dropping h_a0 h_v1374 he_v1375 hinv259 e_v1375 s259 v1374
    store_step with ih.eo__24str_5fflatten s260 v1375 _ hinv260 h64 (hG.rem hrem) h_v1375 as ⟨v1376, s261, hinv261, h_v1376⟩ growing hG carrying h_v1366 h_v1372 h_v1373 dropping h_v1375 hinv260 s260 v1375
    step as ⟨e_v1377, he_v1377⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s261 e_v1377 (by rw [he_v1377]; rfl) h_v1373 h_v1376 hinv261 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1377, s262, hinv262, h_v1377⟩ growing hG carrying h_v1366 h_v1372 dropping h_v1373 h_v1376 he_v1377 hinv261 e_v1377 s261 v1373 v1376
    store_step with ih.eo__24str_5fre_5fconsume_5frec s262 v1366 v1372 v1377 _ _ _ hinv262 h64 (hG.rem hrem) h_v1366 h_v1372 h_v1377 as ⟨v1378, s263, hinv263, h_v1378⟩ growing hG carrying dropping h_v1366 h_v1372 h_v1377 hinv262 s262 v1366 v1372 v1377
    store_step with ih.eo__24str_5fmembership_5fstr s263 v1378 _ hinv263 h64 (hG.rem hrem) h_v1378 as ⟨v1379, s264, hinv264, h_v1379⟩ growing hG carrying dropping h_v1378 hinv263 s263 v1378
    ite_done hinv264 hG with (eo_ite_false_rep _ hx_1357 h_v1379)
  · ite_branch hbv_1357
    ite_stuck hinv246 hG with hx_1357

end pathos_compiled_checker
