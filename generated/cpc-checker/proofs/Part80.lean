module
public import $PROOFS$.Head
public import $PROOFS$.Part77
public import $PROOFS$.Part78
public import $PROOFS$.Part79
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

set_option maxHeartbeats 4500000 in
set_option linter.internalConstructors false in
/-- A statement of case 11 of `$str_reduction_pred`, proved on its own (`lift_pass`). -/
theorem case_11_eo__24str_5freduction_5fpred_more_268 (n : Nat) (ih : Specs n) (s116 : Store) (v8 v124 v5 v123 v112 v80 v70 v55 v2 v54 v38 : Term) {x_v8 x_v5 x_v123 x_v112 x_v80 x_v70 x_v2 x_v54 x_v38 : Eo.Term}
    (hinv116 : s116.Inv) (h64 : Platform64) (hrem : s116.remaining ≤ n) (h_v8 : Represents.rep s116 v8 x_v8) (h_v124 : Represents.rep s116 v124 (Eo.Term.UOp Eo.UserOp.or)) (h_v5 : Represents.rep s116 v5 x_v5) (h_v123 : Represents.rep s116 v123 x_v123) (h_v112 : Represents.rep s116 v112 x_v112) (h_v80 : Represents.rep s116 v80 x_v80) (h_v70 : Represents.rep s116 v70 x_v70) (h_v55 : Represents.rep s116 v55 (Eo.Term.UOp Eo.UserOp.and)) (h_v2 : Represents.rep s116 v2 x_v2) (h_v54 : Represents.rep s116 v54 x_v54) (h_v38 : Represents.rep s116 v38 x_v38) (hn_v8 : x_v8 ≠ Eo.Term.Stuck) (hn_v5 : x_v5 ≠ Eo.Term.Stuck) (hn_v123 : x_v123 ≠ Eo.Term.Stuck) (hn_v112 : x_v112 ≠ Eo.Term.Stuck) (hn_v80 : x_v80 ≠ Eo.Term.Stuck) (hn_v70 : x_v70 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_v54 : x_v54 ≠ Eo.Term.Stuck) (hn_v38 : x_v38 ≠ Eo.Term.Stuck) :
    more_268_eo__24str_5freduction_5fpred s116 v8 v124 v5 v123 v112 v80 v70 v55 v2 v54 v38 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) => Represents.rep s' t (Eo.Term.Apply x_v38 (Eo.Term.Apply x_v54 (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) (Eo.Term.Apply x_v70 (Eo.Term.Apply x_v80 (Eo.Term.Apply x_v112 (Eo.Term.Apply x_v123 (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.leq) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (Eo.Term.UOp Eo.UserOp.Int))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v8)) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (Eo.Term.UOp Eo.UserOp.Int)))))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v8) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (Eo.Term.UOp Eo.UserOp.Int))) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (Eo.Term.UOp Eo.UserOp.Int)))) x_v5))) (Eo.Term.Boolean false)))))))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof_re) x_v8) x_v5) x_v2))) (Eo.Term.Numeral (-1)))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.geq) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof_re) x_v8) x_v5) x_v2))) x_v2)) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.forall) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (Eo.Term.UOp Eo.UserOp.Int))) (Eo.Term.__eo_List_nil))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.geq) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (Eo.Term.UOp Eo.UserOp.Int))) (Eo.Term.Numeral (0))))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.leq) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (Eo.Term.UOp Eo.UserOp.Int))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v8)) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof_re) x_v8) x_v5) x_v2)))))) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v8) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof_re) x_v8) x_v5) x_v2))) (Eo.__eo_mk_var (Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (Eo.Term.UOp Eo.UserOp.Int)))) x_v5))) (Eo.Term.Boolean false))))))) (Eo.Term.Boolean true)))) (Eo.Term.Boolean false)))) (Eo.Term.Boolean true)))))
      | core.result.Result.Ok none => False
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_268_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s116
  store_step with CtorSpec.eo_not.constant s116 hinv116 h64 as ⟨v125, s117, hinv117, h_v125⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 dropping hinv116 s116
  store_step with CtorSpec.eo__3c_3d.constant s117 hinv117 h64 as ⟨v126, s118, hinv118, h_v126⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 dropping hinv117 s117
  step as ⟨e_v127, he_v127⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s118 _ _ rfl hinv118 h64 as ⟨v127, s119, hinv119, h_v127⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v126 dropping hinv118 s118
  replace h_v127 := Represents.rep_of_eq h_v127 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v127]; decide)
  store_step with CtorSpec.eo_Int.constant s119 hinv119 h64 as ⟨v128, s120, hinv120, h_v128⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v126 h_v127 dropping he_v127 hinv119 e_v127 s119
  step as ⟨e_v129, he_v129⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s120 e_v129 (by rw [he_v129]; rfl) h_v127 h_v128 hinv120 h64 as ⟨v129, s121, hinv121, h_v129⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v126 dropping h_v127 h_v128 he_v129 hinv120 e_v129 s120 v127 v128
  store_step with Store.apply_rep s121 v126 v129 _ _ hinv121 h64 h_v126 h_v129 (by ns_tac) (by ns_tac) as ⟨v130, s122, hinv122, h_v130⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 dropping h_v126 h_v129 hinv121 s121 v126 v129
  store_step with CtorSpec.eo__2d.constant s122 hinv122 h64 as ⟨v131, s123, hinv123, h_v131⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 dropping hinv122 s122
  store_step with CtorSpec.eo_str_2elen.constant s123 hinv123 h64 as ⟨v132, s124, hinv124, h_v132⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 h_v131 dropping hinv123 s123
  store_step with Store.apply_rep s124 v132 v8 _ _ hinv124 h64 h_v132 h_v8 (by ns_tac) (by ns_tac) as ⟨v133, s125, hinv125, h_v133⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 h_v131 dropping h_v132 hinv124 s124 v132
  store_step with Store.apply_rep s125 v131 v133 _ _ hinv125 h64 h_v131 h_v133 (by ns_tac) (by ns_tac) as ⟨v134, s126, hinv126, h_v134⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 dropping h_v131 h_v133 hinv125 s125 v131 v133
  step as ⟨e_v135, he_v135⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s126 _ _ rfl hinv126 h64 as ⟨v135, s127, hinv127, h_v135⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 h_v134 dropping hinv126 s126
  replace h_v135 := Represents.rep_of_eq h_v135 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v135]; decide)
  store_step with CtorSpec.eo_Int.constant s127 hinv127 h64 as ⟨v136, s128, hinv128, h_v136⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 h_v134 h_v135 dropping he_v135 hinv127 e_v135 s127
  step as ⟨e_v137, he_v137⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s128 e_v137 (by rw [he_v137]; rfl) h_v135 h_v136 hinv128 h64 as ⟨v137, s129, hinv129, h_v137⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 h_v134 dropping h_v135 h_v136 he_v137 hinv128 e_v137 s128 v135 v136
  store_step with Store.apply_rep s129 v134 v137 _ _ hinv129 h64 h_v134 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s130, hinv130, h_v138⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 h_v130 dropping h_v134 h_v137 hinv129 s129 v134 v137
  store_step with Store.apply_rep s130 v130 v138 _ _ hinv130 h64 h_v130 h_v138 (by ns_tac) (by ns_tac) as ⟨v139, s131, hinv131, h_v139⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 h_v125 dropping h_v130 h_v138 hinv130 s130 v130 v138
  store_step with Store.apply_rep s131 v125 v139 _ _ hinv131 h64 h_v125 h_v139 (by ns_tac) (by ns_tac) as ⟨v140, s132, hinv132, h_v140⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v124 dropping h_v125 h_v139 hinv131 s131 v125 v139
  store_step with Store.apply_rep s132 v124 v140 _ _ hinv132 h64 h_v124 h_v140 (by ns_tac) (by ns_tac) as ⟨v141, s133, hinv133, h_v141⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 dropping h_v124 h_v140 hinv132 s132 v124 v140
  store_step with CtorSpec.eo_or.constant s133 hinv133 h64 as ⟨v142, s134, hinv134, h_v142⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 dropping hinv133 s133
  store_step with CtorSpec.eo_not.constant s134 hinv134 h64 as ⟨v143, s135, hinv135, h_v143⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 dropping hinv134 s134
  store_step with CtorSpec.eo_str_2ein_5fre.constant s135 hinv135 h64 as ⟨v144, s136, hinv136, h_v144⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 dropping hinv135 s135
  store_step with CtorSpec.eo_str_2esubstr.constant s136 hinv136 h64 as ⟨v145, s137, hinv137, h_v145⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 dropping hinv136 s136
  store_step with Store.apply_rep s137 v145 v8 _ _ hinv137 h64 h_v145 h_v8 (by ns_tac) (by ns_tac) as ⟨v146, s138, hinv138, h_v146⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 dropping h_v145 hinv137 s137 v145
  step as ⟨e_v147, he_v147⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s138 _ _ rfl hinv138 h64 as ⟨v147, s139, hinv139, h_v147⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 h_v146 dropping hinv138 s138
  replace h_v147 := Represents.rep_of_eq h_v147 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v147]; decide)
  store_step with CtorSpec.eo_Int.constant s139 hinv139 h64 as ⟨v148, s140, hinv140, h_v148⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 h_v146 h_v147 dropping he_v147 hinv139 e_v147 s139
  step as ⟨e_v149, he_v149⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s140 e_v149 (by rw [he_v149]; rfl) h_v147 h_v148 hinv140 h64 as ⟨v149, s141, hinv141, h_v149⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 h_v146 dropping h_v147 h_v148 he_v149 hinv140 e_v149 s140 v147 v148
  store_step with Store.apply_rep s141 v146 v149 _ _ hinv141 h64 h_v146 h_v149 (by ns_tac) (by ns_tac) as ⟨v150, s142, hinv142, h_v150⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 dropping h_v146 h_v149 hinv141 s141 v146 v149
  step as ⟨e_v151, he_v151⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s142 _ _ rfl hinv142 h64 as ⟨v151, s143, hinv143, h_v151⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 h_v150 dropping hinv142 s142
  replace h_v151 := Represents.rep_of_eq h_v151 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v151]; decide)
  store_step with CtorSpec.eo_Int.constant s143 hinv143 h64 as ⟨v152, s144, hinv144, h_v152⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 h_v150 h_v151 dropping he_v151 hinv143 e_v151 s143
  step as ⟨e_v153, he_v153⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s144 e_v153 (by rw [he_v153]; rfl) h_v151 h_v152 hinv144 h64 as ⟨v153, s145, hinv145, h_v153⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 h_v150 dropping h_v151 h_v152 he_v153 hinv144 e_v153 s144 v151 v152
  store_step with Store.apply_rep s145 v150 v153 _ _ hinv145 h64 h_v150 h_v153 (by ns_tac) (by ns_tac) as ⟨v154, s146, hinv146, h_v154⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 h_v144 dropping h_v150 h_v153 hinv145 s145 v150 v153
  store_step with Store.apply_rep s146 v144 v154 _ _ hinv146 h64 h_v144 h_v154 (by ns_tac) (by ns_tac) as ⟨v155, s147, hinv147, h_v155⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 dropping h_v144 h_v154 hinv146 s146 v144 v154
  store_step with Store.apply_rep s147 v155 v5 _ _ hinv147 h64 h_v155 h_v5 (by ns_tac) (by ns_tac) as ⟨v156, s148, hinv148, h_v156⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 h_v143 dropping h_v155 hinv147 s147 v155
  store_step with Store.apply_rep s148 v143 v156 _ _ hinv148 h64 h_v143 h_v156 (by ns_tac) (by ns_tac) as ⟨v157, s149, hinv149, h_v157⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v142 dropping h_v143 h_v156 hinv148 s148 v143 v156
  store_step with Store.apply_rep s149 v142 v157 _ _ hinv149 h64 h_v142 h_v157 (by ns_tac) (by ns_tac) as ⟨v158, s150, hinv150, h_v158⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 dropping h_v142 h_v157 hinv149 s149 v142 v157
  store_step with Store.literal_boolean_spec s150 false hinv150 h64 as ⟨v159, s151, hinv151, h_v159⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 h_v158 dropping hinv150 s150
  store_step with Store.apply_rep s151 v158 v159 _ _ hinv151 h64 h_v158 h_v159 (by ns_tac) (by ns_tac) as ⟨v160, s152, hinv152, h_v160⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 h_v141 dropping h_v158 h_v159 hinv151 s151 v158 v159
  store_step with Store.apply_rep s152 v141 v160 _ _ hinv152 h64 h_v141 h_v160 (by ns_tac) (by ns_tac) as ⟨v161, s153, hinv153, h_v161⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 dropping h_v141 h_v160 hinv152 s152 v141 v160
  store_step with Store.apply_rep s153 v123 v161 _ _ hinv153 h64 h_v123 h_v161 (by ns_tac) (by ns_tac) as ⟨v162, s154, hinv154, h_v162⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 dropping h_v123 h_v161 hinv153 s153 v123 v161
  store_step with Store.apply_rep s154 v112 v162 _ _ hinv154 h64 h_v112 h_v162 (by ns_tac) (by ns_tac) as ⟨v163, s155, hinv155, h_v163⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 dropping h_v112 h_v162 hinv154 s154 v112 v162
  store_step with Store.apply_rep s155 v80 v163 _ _ hinv155 h64 h_v80 h_v163 (by ns_tac) (by ns_tac) as ⟨v164, s156, hinv156, h_v164⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 dropping h_v163 h_v80 hinv155 s155 v163 v80
  store_step with Store.apply_rep s156 v70 v164 _ _ hinv156 h64 h_v70 h_v164 (by ns_tac) (by ns_tac) as ⟨v165, s157, hinv157, h_v165⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 dropping h_v164 h_v70 hinv156 s156 v164 v70
  store_step with Store.apply_rep s157 v55 v165 _ _ hinv157 h64 h_v55 h_v165 (by ns_tac) (by ns_tac) as ⟨v166, s158, hinv158, h_v166⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 dropping h_v165 h_v55 hinv157 s157 v165 v55
  store_step with CtorSpec.eo_and.constant s158 hinv158 h64 as ⟨v167, s159, hinv159, h_v167⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 dropping hinv158 s158
  store_step with CtorSpec.eo_or.constant s159 hinv159 h64 as ⟨v168, s160, hinv160, h_v168⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 dropping hinv159 s159
  store_step with CtorSpec.eo__3d.constant s160 hinv160 h64 as ⟨v169, s161, hinv161, h_v169⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 dropping hinv160 s160
  store_step with CtorSpec.eo__40purify.constant s161 hinv161 h64 as ⟨v170, s162, hinv162, h_v170⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v169 dropping hinv161 s161
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s162 hinv162 h64 as ⟨v171, s163, hinv163, h_v171⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v169 h_v170 dropping hinv162 s162
  store_step with Store.apply_rep s163 v171 v8 _ _ hinv163 h64 h_v171 h_v8 (by ns_tac) (by ns_tac) as ⟨v172, s164, hinv164, h_v172⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v169 h_v170 dropping h_v171 hinv163 s163 v171
  store_step with Store.apply_rep s164 v172 v5 _ _ hinv164 h64 h_v172 h_v5 (by ns_tac) (by ns_tac) as ⟨v173, s165, hinv165, h_v173⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v169 h_v170 dropping h_v172 hinv164 s164 v172
  store_step with Store.apply_rep s165 v173 v2 _ _ hinv165 h64 h_v173 h_v2 (by ns_tac) (by ns_tac) as ⟨v174, s166, hinv166, h_v174⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v169 h_v170 dropping h_v173 hinv165 s165 v173
  store_step with Store.apply_rep s166 v170 v174 _ _ hinv166 h64 h_v170 h_v174 (by ns_tac) (by ns_tac) as ⟨v175, s167, hinv167, h_v175⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v169 dropping h_v170 h_v174 hinv166 s166 v170 v174
  store_step with Store.apply_rep s167 v169 v175 _ _ hinv167 h64 h_v169 h_v175 (by ns_tac) (by ns_tac) as ⟨v176, s168, hinv168, h_v176⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 dropping h_v169 h_v175 hinv167 s167 v169 v175
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s168 1#u32 (-1) (by rfl) hinv168 h64 as ⟨v177, s169, hinv169, h_v177⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 h_v176 dropping hinv168 s168
  store_step with Store.apply_rep s169 v176 v177 _ _ hinv169 h64 h_v176 h_v177 (by ns_tac) (by ns_tac) as ⟨v178, s170, hinv170, h_v178⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v168 dropping h_v176 h_v177 hinv169 s169 v176 v177
  store_step with Store.apply_rep s170 v168 v178 _ _ hinv170 h64 h_v168 h_v178 (by ns_tac) (by ns_tac) as ⟨v179, s171, hinv171, h_v179⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 dropping h_v168 h_v178 hinv170 s170 v168 v178
  store_step with CtorSpec.eo_or.constant s171 hinv171 h64 as ⟨v180, s172, hinv172, h_v180⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 dropping hinv171 s171
  store_step with CtorSpec.eo_and.constant s172 hinv172 h64 as ⟨v181, s173, hinv173, h_v181⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 dropping hinv172 s172
  store_step with CtorSpec.eo__3e_3d.constant s173 hinv173 h64 as ⟨v182, s174, hinv174, h_v182⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 dropping hinv173 s173
  store_step with CtorSpec.eo__40purify.constant s174 hinv174 h64 as ⟨v183, s175, hinv175, h_v183⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 h_v182 dropping hinv174 s174
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s175 hinv175 h64 as ⟨v184, s176, hinv176, h_v184⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 h_v182 h_v183 dropping hinv175 s175
  store_step with Store.apply_rep s176 v184 v8 _ _ hinv176 h64 h_v184 h_v8 (by ns_tac) (by ns_tac) as ⟨v185, s177, hinv177, h_v185⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 h_v182 h_v183 dropping h_v184 hinv176 s176 v184
  store_step with Store.apply_rep s177 v185 v5 _ _ hinv177 h64 h_v185 h_v5 (by ns_tac) (by ns_tac) as ⟨v186, s178, hinv178, h_v186⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 h_v182 h_v183 dropping h_v185 hinv177 s177 v185
  store_step with Store.apply_rep s178 v186 v2 _ _ hinv178 h64 h_v186 h_v2 (by ns_tac) (by ns_tac) as ⟨v187, s179, hinv179, h_v187⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 h_v182 h_v183 dropping h_v186 hinv178 s178 v186
  store_step with Store.apply_rep s179 v183 v187 _ _ hinv179 h64 h_v183 h_v187 (by ns_tac) (by ns_tac) as ⟨v188, s180, hinv180, h_v188⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 h_v182 dropping h_v183 h_v187 hinv179 s179 v183 v187
  store_step with Store.apply_rep s180 v182 v188 _ _ hinv180 h64 h_v182 h_v188 (by ns_tac) (by ns_tac) as ⟨v189, s181, hinv181, h_v189⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 dropping h_v182 h_v188 hinv180 s180 v182 v188
  store_step with Store.apply_rep s181 v189 v2 _ _ hinv181 h64 h_v189 h_v2 (by ns_tac) (by ns_tac) as ⟨v190, s182, hinv182, h_v190⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v181 dropping h_v189 hinv181 s181 v189
  store_step with Store.apply_rep s182 v181 v190 _ _ hinv182 h64 h_v181 h_v190 (by ns_tac) (by ns_tac) as ⟨v191, s183, hinv183, h_v191⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 dropping h_v181 h_v190 hinv182 s182 v181 v190
  store_step with CtorSpec.eo_and.constant s183 hinv183 h64 as ⟨v192, s184, hinv184, h_v192⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 dropping hinv183 s183
  store_step with CtorSpec.eo_not.constant s184 hinv184 h64 as ⟨v193, s185, hinv185, h_v193⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 dropping hinv184 s184
  store_step with CtorSpec.eo_forall.constant s185 hinv185 h64 as ⟨v194, s186, hinv186, h_v194⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 dropping hinv185 s185
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s186 hinv186 h64 as ⟨v195, s187, hinv187, h_v195⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 dropping hinv186 s186
  step as ⟨e_v196, he_v196⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s187 _ _ rfl hinv187 h64 as ⟨v196, s188, hinv188, h_v196⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 h_v195 dropping hinv187 s187
  replace h_v196 := Represents.rep_of_eq h_v196 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v196]; decide)
  store_step with CtorSpec.eo_Int.constant s188 hinv188 h64 as ⟨v197, s189, hinv189, h_v197⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 h_v195 h_v196 dropping he_v196 hinv188 e_v196 s188
  step as ⟨e_v198, he_v198⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s189 e_v198 (by rw [he_v198]; rfl) h_v196 h_v197 hinv189 h64 as ⟨v198, s190, hinv190, h_v198⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 h_v195 dropping h_v196 h_v197 he_v198 hinv189 e_v198 s189 v196 v197
  store_step with Store.apply_rep s190 v195 v198 _ _ hinv190 h64 h_v195 h_v198 (by ns_tac) (by ns_tac) as ⟨v199, s191, hinv191, h_v199⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 dropping h_v195 h_v198 hinv190 s190 v195 v198
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s191 hinv191 h64 as ⟨v200, s192, hinv192, h_v200⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 h_v199 dropping hinv191 s191
  store_step with Store.apply_rep s192 v199 v200 _ _ hinv192 h64 h_v199 h_v200 (by ns_tac) (by ns_tac) as ⟨v201, s193, hinv193, h_v201⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v194 dropping h_v199 h_v200 hinv192 s192 v199 v200
  store_step with Store.apply_rep s193 v194 v201 _ _ hinv193 h64 h_v194 h_v201 (by ns_tac) (by ns_tac) as ⟨v202, s194, hinv194, h_v202⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 dropping h_v194 h_v201 hinv193 s193 v194 v201
  store_step with CtorSpec.eo_or.constant s194 hinv194 h64 as ⟨v203, s195, hinv195, h_v203⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 dropping hinv194 s194
  store_step with CtorSpec.eo_not.constant s195 hinv195 h64 as ⟨v204, s196, hinv196, h_v204⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 dropping hinv195 s195
  store_step with CtorSpec.eo__3e_3d.constant s196 hinv196 h64 as ⟨v205, s197, hinv197, h_v205⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 dropping hinv196 s196
  step as ⟨e_v206, he_v206⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s197 _ _ rfl hinv197 h64 as ⟨v206, s198, hinv198, h_v206⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 h_v205 dropping hinv197 s197
  replace h_v206 := Represents.rep_of_eq h_v206 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v206]; decide)
  store_step with CtorSpec.eo_Int.constant s198 hinv198 h64 as ⟨v207, s199, hinv199, h_v207⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 h_v205 h_v206 dropping he_v206 hinv198 e_v206 s198
  step as ⟨e_v208, he_v208⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s199 e_v208 (by rw [he_v208]; rfl) h_v206 h_v207 hinv199 h64 as ⟨v208, s200, hinv200, h_v208⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 h_v205 dropping h_v206 h_v207 he_v208 hinv199 e_v208 s199 v206 v207
  store_step with Store.apply_rep s200 v205 v208 _ _ hinv200 h64 h_v205 h_v208 (by ns_tac) (by ns_tac) as ⟨v209, s201, hinv201, h_v209⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 dropping h_v205 h_v208 hinv200 s200 v205 v208
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s201 0#u32 (0) (by rfl) hinv201 h64 as ⟨v210, s202, hinv202, h_v210⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 h_v209 dropping hinv201 s201
  store_step with Store.apply_rep s202 v209 v210 _ _ hinv202 h64 h_v209 h_v210 (by ns_tac) (by ns_tac) as ⟨v211, s203, hinv203, h_v211⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 h_v204 dropping h_v209 h_v210 hinv202 s202 v209 v210
  store_step with Store.apply_rep s203 v204 v211 _ _ hinv203 h64 h_v204 h_v211 (by ns_tac) (by ns_tac) as ⟨v212, s204, hinv204, h_v212⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v203 dropping h_v204 h_v211 hinv203 s203 v204 v211
  store_step with Store.apply_rep s204 v203 v212 _ _ hinv204 h64 h_v203 h_v212 (by ns_tac) (by ns_tac) as ⟨v213, s205, hinv205, h_v213⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 dropping h_v203 h_v212 hinv204 s204 v203 v212
  store_step with CtorSpec.eo_or.constant s205 hinv205 h64 as ⟨v214, s206, hinv206, h_v214⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 dropping hinv205 s205
  store_step with CtorSpec.eo_not.constant s206 hinv206 h64 as ⟨v215, s207, hinv207, h_v215⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 dropping hinv206 s206
  store_step with CtorSpec.eo__3c_3d.constant s207 hinv207 h64 as ⟨v216, s208, hinv208, h_v216⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 dropping hinv207 s207
  step as ⟨e_v217, he_v217⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s208 _ _ rfl hinv208 h64 as ⟨v217, s209, hinv209, h_v217⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v216 dropping hinv208 s208
  replace h_v217 := Represents.rep_of_eq h_v217 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v217]; decide)
  store_step with CtorSpec.eo_Int.constant s209 hinv209 h64 as ⟨v218, s210, hinv210, h_v218⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v216 h_v217 dropping he_v217 hinv209 e_v217 s209
  step as ⟨e_v219, he_v219⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s210 e_v219 (by rw [he_v219]; rfl) h_v217 h_v218 hinv210 h64 as ⟨v219, s211, hinv211, h_v219⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v216 dropping h_v217 h_v218 he_v219 hinv210 e_v219 s210 v217 v218
  store_step with Store.apply_rep s211 v216 v219 _ _ hinv211 h64 h_v216 h_v219 (by ns_tac) (by ns_tac) as ⟨v220, s212, hinv212, h_v220⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 dropping h_v216 h_v219 hinv211 s211 v216 v219
  store_step with CtorSpec.eo__2d.constant s212 hinv212 h64 as ⟨v221, s213, hinv213, h_v221⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 dropping hinv212 s212
  store_step with CtorSpec.eo_str_2elen.constant s213 hinv213 h64 as ⟨v222, s214, hinv214, h_v222⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v221 dropping hinv213 s213
  store_step with Store.apply_rep s214 v222 v8 _ _ hinv214 h64 h_v222 h_v8 (by ns_tac) (by ns_tac) as ⟨v223, s215, hinv215, h_v223⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v221 dropping h_v222 hinv214 s214 v222
  store_step with Store.apply_rep s215 v221 v223 _ _ hinv215 h64 h_v221 h_v223 (by ns_tac) (by ns_tac) as ⟨v224, s216, hinv216, h_v224⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 dropping h_v221 h_v223 hinv215 s215 v221 v223
  store_step with CtorSpec.eo__40purify.constant s216 hinv216 h64 as ⟨v225, s217, hinv217, h_v225⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v224 dropping hinv216 s216
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s217 hinv217 h64 as ⟨v226, s218, hinv218, h_v226⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v224 h_v225 dropping hinv217 s217
  store_step with Store.apply_rep s218 v226 v8 _ _ hinv218 h64 h_v226 h_v8 (by ns_tac) (by ns_tac) as ⟨v227, s219, hinv219, h_v227⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v224 h_v225 dropping h_v226 hinv218 s218 v226
  store_step with Store.apply_rep s219 v227 v5 _ _ hinv219 h64 h_v227 h_v5 (by ns_tac) (by ns_tac) as ⟨v228, s220, hinv220, h_v228⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v224 h_v225 dropping h_v227 hinv219 s219 v227
  store_step with Store.apply_rep s220 v228 v2 _ _ hinv220 h64 h_v228 h_v2 (by ns_tac) (by ns_tac) as ⟨v229, s221, hinv221, h_v229⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v224 h_v225 dropping h_v228 hinv220 s220 v228
  store_step with Store.apply_rep s221 v225 v229 _ _ hinv221 h64 h_v225 h_v229 (by ns_tac) (by ns_tac) as ⟨v230, s222, hinv222, h_v230⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 h_v224 dropping h_v225 h_v229 hinv221 s221 v225 v229
  store_step with Store.apply_rep s222 v224 v230 _ _ hinv222 h64 h_v224 h_v230 (by ns_tac) (by ns_tac) as ⟨v231, s223, hinv223, h_v231⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 h_v220 dropping h_v224 h_v230 hinv222 s222 v224 v230
  store_step with Store.apply_rep s223 v220 v231 _ _ hinv223 h64 h_v220 h_v231 (by ns_tac) (by ns_tac) as ⟨v232, s224, hinv224, h_v232⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 h_v215 dropping h_v220 h_v231 hinv223 s223 v220 v231
  store_step with Store.apply_rep s224 v215 v232 _ _ hinv224 h64 h_v215 h_v232 (by ns_tac) (by ns_tac) as ⟨v233, s225, hinv225, h_v233⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v214 dropping h_v215 h_v232 hinv224 s224 v215 v232
  store_step with Store.apply_rep s225 v214 v233 _ _ hinv225 h64 h_v214 h_v233 (by ns_tac) (by ns_tac) as ⟨v234, s226, hinv226, h_v234⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 dropping h_v214 h_v233 hinv225 s225 v214 v233
  store_step with CtorSpec.eo_or.constant s226 hinv226 h64 as ⟨v235, s227, hinv227, h_v235⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 dropping hinv226 s226
  store_step with CtorSpec.eo_not.constant s227 hinv227 h64 as ⟨v236, s228, hinv228, h_v236⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 dropping hinv227 s227
  store_step with CtorSpec.eo_str_2ein_5fre.constant s228 hinv228 h64 as ⟨v237, s229, hinv229, h_v237⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 dropping hinv228 s228
  store_step with CtorSpec.eo_str_2esubstr.constant s229 hinv229 h64 as ⟨v238, s230, hinv230, h_v238⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 dropping hinv229 s229
  store_step with Store.apply_rep s230 v238 v8 _ _ hinv230 h64 h_v238 h_v8 (by ns_tac) (by ns_tac) as ⟨v239, s231, hinv231, h_v239⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 dropping h_v238 hinv230 s230 v238
  store_step with CtorSpec.eo__40purify.constant s231 hinv231 h64 as ⟨v240, s232, hinv232, h_v240⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v239 dropping hinv231 s231
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s232 hinv232 h64 as ⟨v241, s233, hinv233, h_v241⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v239 h_v240 dropping hinv232 s232
  store_step with Store.apply_rep s233 v241 v8 _ _ hinv233 h64 h_v241 h_v8 (by ns_tac) (by ns_tac) as ⟨v242, s234, hinv234, h_v242⟩ growing hG carrying h_v2 h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v239 h_v240 dropping h_v241 h_v8 hinv233 s233 v241 v8
  store_step with Store.apply_rep s234 v242 v5 _ _ hinv234 h64 h_v242 h_v5 (by ns_tac) (by ns_tac) as ⟨v243, s235, hinv235, h_v243⟩ growing hG carrying h_v2 h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v239 h_v240 dropping h_v242 hinv234 s234 v242
  store_step with Store.apply_rep s235 v243 v2 _ _ hinv235 h64 h_v243 h_v2 (by ns_tac) (by ns_tac) as ⟨v244, s236, hinv236, h_v244⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v239 h_v240 dropping h_v2 h_v243 hinv235 s235 v2 v243
  store_step with Store.apply_rep s236 v240 v244 _ _ hinv236 h64 h_v240 h_v244 (by ns_tac) (by ns_tac) as ⟨v245, s237, hinv237, h_v245⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v239 dropping h_v240 h_v244 hinv236 s236 v240 v244
  store_step with Store.apply_rep s237 v239 v245 _ _ hinv237 h64 h_v239 h_v245 (by ns_tac) (by ns_tac) as ⟨v246, s238, hinv238, h_v246⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 dropping h_v239 h_v245 hinv237 s237 v239 v245
  step as ⟨e_v247, he_v247⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s238 _ _ rfl hinv238 h64 as ⟨v247, s239, hinv239, h_v247⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v246 dropping hinv238 s238
  replace h_v247 := Represents.rep_of_eq h_v247 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v247]; decide)
  store_step with CtorSpec.eo_Int.constant s239 hinv239 h64 as ⟨v248, s240, hinv240, h_v248⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v246 h_v247 dropping he_v247 hinv239 e_v247 s239
  step as ⟨e_v249, he_v249⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s240 e_v249 (by rw [he_v249]; rfl) h_v247 h_v248 hinv240 h64 as ⟨v249, s241, hinv241, h_v249⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 h_v246 dropping h_v247 h_v248 he_v249 hinv240 e_v249 s240 v247 v248
  store_step with Store.apply_rep s241 v246 v249 _ _ hinv241 h64 h_v246 h_v249 (by ns_tac) (by ns_tac) as ⟨v250, s242, hinv242, h_v250⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 h_v237 dropping h_v246 h_v249 hinv241 s241 v246 v249
  store_step with Store.apply_rep s242 v237 v250 _ _ hinv242 h64 h_v237 h_v250 (by ns_tac) (by ns_tac) as ⟨v251, s243, hinv243, h_v251⟩ growing hG carrying h_v5 h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 dropping h_v237 h_v250 hinv242 s242 v237 v250
  store_step with Store.apply_rep s243 v251 v5 _ _ hinv243 h64 h_v251 h_v5 (by ns_tac) (by ns_tac) as ⟨v252, s244, hinv244, h_v252⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 h_v236 dropping h_v251 h_v5 hinv243 s243 v251 v5
  store_step with Store.apply_rep s244 v236 v252 _ _ hinv244 h64 h_v236 h_v252 (by ns_tac) (by ns_tac) as ⟨v253, s245, hinv245, h_v253⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v235 dropping h_v236 h_v252 hinv244 s244 v236 v252
  store_step with Store.apply_rep s245 v235 v253 _ _ hinv245 h64 h_v235 h_v253 (by ns_tac) (by ns_tac) as ⟨v254, s246, hinv246, h_v254⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 dropping h_v235 h_v253 hinv245 s245 v235 v253
  store_step with Store.literal_boolean_spec s246 false hinv246 h64 as ⟨v255, s247, hinv247, h_v255⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 h_v254 dropping hinv246 s246
  store_step with Store.apply_rep s247 v254 v255 _ _ hinv247 h64 h_v254 h_v255 (by ns_tac) (by ns_tac) as ⟨v256, s248, hinv248, h_v256⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 h_v234 dropping h_v254 h_v255 hinv247 s247 v254 v255
  store_step with Store.apply_rep s248 v234 v256 _ _ hinv248 h64 h_v234 h_v256 (by ns_tac) (by ns_tac) as ⟨v257, s249, hinv249, h_v257⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 h_v213 dropping h_v234 h_v256 hinv248 s248 v234 v256
  store_step with Store.apply_rep s249 v213 v257 _ _ hinv249 h64 h_v213 h_v257 (by ns_tac) (by ns_tac) as ⟨v258, s250, hinv250, h_v258⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 h_v202 dropping h_v213 h_v257 hinv249 s249 v213 v257
  store_step with Store.apply_rep s250 v202 v258 _ _ hinv250 h64 h_v202 h_v258 (by ns_tac) (by ns_tac) as ⟨v259, s251, hinv251, h_v259⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 h_v193 dropping h_v202 h_v258 hinv250 s250 v202 v258
  store_step with Store.apply_rep s251 v193 v259 _ _ hinv251 h64 h_v193 h_v259 (by ns_tac) (by ns_tac) as ⟨v260, s252, hinv252, h_v260⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v192 dropping h_v193 h_v259 hinv251 s251 v193 v259
  store_step with Store.apply_rep s252 v192 v260 _ _ hinv252 h64 h_v192 h_v260 (by ns_tac) (by ns_tac) as ⟨v261, s253, hinv253, h_v261⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 dropping h_v192 h_v260 hinv252 s252 v192 v260
  store_step with Store.literal_boolean_spec s253 true hinv253 h64 as ⟨v262, s254, hinv254, h_v262⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 h_v261 dropping hinv253 s253
  store_step with Store.apply_rep s254 v261 v262 _ _ hinv254 h64 h_v261 h_v262 (by ns_tac) (by ns_tac) as ⟨v263, s255, hinv255, h_v263⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 h_v191 dropping h_v261 h_v262 hinv254 s254 v261 v262
  store_step with Store.apply_rep s255 v191 v263 _ _ hinv255 h64 h_v191 h_v263 (by ns_tac) (by ns_tac) as ⟨v264, s256, hinv256, h_v264⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v180 dropping h_v191 h_v263 hinv255 s255 v191 v263
  store_step with Store.apply_rep s256 v180 v264 _ _ hinv256 h64 h_v180 h_v264 (by ns_tac) (by ns_tac) as ⟨v265, s257, hinv257, h_v265⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 dropping h_v180 h_v264 hinv256 s256 v180 v264
  store_step with Store.literal_boolean_spec s257 false hinv257 h64 as ⟨v266, s258, hinv258, h_v266⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 h_v265 dropping hinv257 s257
  store_step with Store.apply_rep s258 v265 v266 _ _ hinv258 h64 h_v265 h_v266 (by ns_tac) (by ns_tac) as ⟨v267, s259, hinv259, h_v267⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 h_v179 dropping h_v265 h_v266 hinv258 s258 v265 v266
  store_step with Store.apply_rep s259 v179 v267 _ _ hinv259 h64 h_v179 h_v267 (by ns_tac) (by ns_tac) as ⟨v268, s260, hinv260, h_v268⟩ growing hG carrying h_v38 h_v54 h_v166 h_v167 dropping h_v179 h_v267 hinv259 s259 v179 v267
  store_step with Store.apply_rep s260 v167 v268 _ _ hinv260 h64 h_v167 h_v268 (by ns_tac) (by ns_tac) as ⟨v269, s261, hinv261, h_v269⟩ growing hG carrying h_v38 h_v54 h_v166 dropping h_v167 h_v268 hinv260 s260 v167 v268
  store_step with Store.literal_boolean_spec s261 true hinv261 h64 as ⟨v270, s262, hinv262, h_v270⟩ growing hG carrying h_v38 h_v54 h_v166 h_v269 dropping hinv261 s261
  store_step with Store.apply_rep s262 v269 v270 _ _ hinv262 h64 h_v269 h_v270 (by ns_tac) (by ns_tac) as ⟨v271, s263, hinv263, h_v271⟩ growing hG carrying h_v38 h_v54 h_v166 dropping h_v269 h_v270 hinv262 s262 v269 v270
  store_step with Store.apply_rep s263 v166 v271 _ _ hinv263 h64 h_v166 h_v271 (by ns_tac) (by ns_tac) as ⟨v272, s264, hinv264, h_v272⟩ growing hG carrying h_v38 h_v54 dropping h_v166 h_v271 hinv263 s263 v166 v271
  store_step with Store.apply_rep s264 v54 v272 _ _ hinv264 h64 h_v54 h_v272 (by ns_tac) (by ns_tac) as ⟨v273, s265, hinv265, h_v273⟩ growing hG carrying h_v38 dropping h_v272 h_v54 hinv264 s264 v272 v54
  store_step with Store.apply_rep s265 v38 v273 _ _ hinv265 h64 h_v38 h_v273 (by ns_tac) (by ns_tac) as ⟨v274, s266, hinv266, h_v274⟩ growing hG carrying dropping h_v273 h_v38 hinv265 s265 v273 v38
  tail_done hinv266 hG with h_v274

set_option maxHeartbeats 3480000 in
theorem case_11_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_11_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_11
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_11
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_11
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_11
  store_step with CtorSpec.eo_ite.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with CtorSpec.eo__3e.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping hinv3 s3
  store_step with Store.apply_rep s4 v12 v2 _ _ hinv4 h64 h_v12 h_v2 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_v12 hinv4 s4 v12
  store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 h_v13 dropping hinv5 s5
  store_step with Store.apply_rep s6 v14 v8 _ _ hinv6 h64 h_v14 h_v8 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 h_v13 dropping h_v14 hinv6 s6 v14
  store_step with Store.apply_rep s7 v13 v15 _ _ hinv7 h64 h_v13 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_v13 h_v15 hinv7 s7 v13 v15
  store_step with Store.apply_rep s8 v11 v16 _ _ hinv8 h64 h_v11 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v11 h_v16 hinv8 s8 v11 v16
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 dropping hinv9 s9
  store_step with CtorSpec.eo__3e.constant s10 hinv10 h64 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 h_v18 dropping hinv10 s10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 0#u32 (0) (by rfl) hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 h_v18 h_v19 dropping hinv11 s11
  store_step with Store.apply_rep s12 v19 v20 _ _ hinv12 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 h_v18 dropping h_v19 h_v20 hinv12 s12 v19 v20
  store_step with Store.apply_rep s13 v21 v2 _ _ hinv13 h64 h_v21 h_v2 (by ns_tac) (by ns_tac) as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 h_v18 dropping h_v21 hinv13 s13 v21
  store_step with Store.apply_rep s14 v18 v22 _ _ hinv14 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 dropping h_v18 h_v22 hinv14 s14 v18 v22
  store_step with Store.literal_boolean_spec s15 false hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 h_v23 dropping hinv15 s15
  store_step with Store.apply_rep s16 v23 v24 _ _ hinv16 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v17 dropping h_v23 h_v24 hinv16 s16 v23 v24
  store_step with Store.apply_rep s17 v17 v25 _ _ hinv17 h64 h_v17 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v17 h_v25 hinv17 s17 v17 v25
  store_step with Store.apply_rep s18 v10 v26 _ _ hinv18 h64 h_v10 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v26 hinv18 s18 v10 v26
  store_step with CtorSpec.eo__3d.constant s19 hinv19 h64 as ⟨v28, s20, hinv20, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 dropping hinv19 s19
  store_step with CtorSpec.eo__40purify.constant s20 hinv20 h64 as ⟨v29, s21, hinv21, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v28 dropping hinv20 s20
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s21 hinv21 h64 as ⟨v30, s22, hinv22, h_v30⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v28 h_v29 dropping hinv21 s21
  store_step with Store.apply_rep s22 v30 v8 _ _ hinv22 h64 h_v30 h_v8 (by ns_tac) (by ns_tac) as ⟨v31, s23, hinv23, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v28 h_v29 dropping h_v30 hinv22 s22 v30
  store_step with Store.apply_rep s23 v31 v5 _ _ hinv23 h64 h_v31 h_v5 (by ns_tac) (by ns_tac) as ⟨v32, s24, hinv24, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v28 h_v29 dropping h_v31 hinv23 s23 v31
  store_step with Store.apply_rep s24 v32 v2 _ _ hinv24 h64 h_v32 h_v2 (by ns_tac) (by ns_tac) as ⟨v33, s25, hinv25, h_v33⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v28 h_v29 dropping h_v32 hinv24 s24 v32
  store_step with Store.apply_rep s25 v29 v33 _ _ hinv25 h64 h_v29 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s26, hinv26, h_v34⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v28 dropping h_v29 h_v33 hinv25 s25 v29 v33
  store_step with Store.apply_rep s26 v28 v34 _ _ hinv26 h64 h_v28 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s27, hinv27, h_v35⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 dropping h_v28 h_v34 hinv26 s26 v28 v34
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s27 1#u32 (-1) (by rfl) hinv27 h64 as ⟨v36, s28, hinv28, h_v36⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 h_v35 dropping hinv27 s27
  store_step with Store.apply_rep s28 v35 v36 _ _ hinv28 h64 h_v35 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s29, hinv29, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 dropping h_v35 h_v36 hinv28 s28 v35 v36
  store_step with Store.apply_rep s29 v27 v37 _ _ hinv29 h64 h_v27 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s30, hinv30, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v27 h_v37 hinv29 s29 v27 v37
  store_step with CtorSpec.eo_ite.constant s30 hinv30 h64 as ⟨v39, s31, hinv31, h_v39⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 dropping hinv30 s30
  store_step with CtorSpec.eo_str_2ein_5fre.constant s31 hinv31 h64 as ⟨v40, s32, hinv32, h_v40⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v39 dropping hinv31 s31
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s32 _ _ rfl hinv32 h64 as ⟨v41, s33, hinv33, h_v41⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v39 h_v40 dropping hinv32 s32
  store_step with Store.apply_rep s33 v40 v41 _ _ hinv33 h64 h_v40 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s34, hinv34, h_v42⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v39 dropping h_v40 h_v41 hinv33 s33 v40 v41
  store_step with Store.apply_rep s34 v42 v5 _ _ hinv34 h64 h_v42 h_v5 (by ns_tac) (by ns_tac) as ⟨v43, s35, hinv35, h_v43⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v39 dropping h_v42 hinv34 s34 v42
  store_step with Store.apply_rep s35 v39 v43 _ _ hinv35 h64 h_v39 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s36, hinv36, h_v44⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 dropping h_v39 h_v43 hinv35 s35 v39 v43
  store_step with CtorSpec.eo__3d.constant s36 hinv36 h64 as ⟨v45, s37, hinv37, h_v45⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 dropping hinv36 s36
  store_step with CtorSpec.eo__40purify.constant s37 hinv37 h64 as ⟨v46, s38, hinv38, h_v46⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 h_v45 dropping hinv37 s37
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s38 hinv38 h64 as ⟨v47, s39, hinv39, h_v47⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 h_v45 h_v46 dropping hinv38 s38
  store_step with Store.apply_rep s39 v47 v8 _ _ hinv39 h64 h_v47 h_v8 (by ns_tac) (by ns_tac) as ⟨v48, s40, hinv40, h_v48⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 h_v45 h_v46 dropping h_v47 hinv39 s39 v47
  store_step with Store.apply_rep s40 v48 v5 _ _ hinv40 h64 h_v48 h_v5 (by ns_tac) (by ns_tac) as ⟨v49, s41, hinv41, h_v49⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 h_v45 h_v46 dropping h_v48 hinv40 s40 v48
  store_step with Store.apply_rep s41 v49 v2 _ _ hinv41 h64 h_v49 h_v2 (by ns_tac) (by ns_tac) as ⟨v50, s42, hinv42, h_v50⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 h_v45 h_v46 dropping h_v49 hinv41 s41 v49
  store_step with Store.apply_rep s42 v46 v50 _ _ hinv42 h64 h_v46 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s43, hinv43, h_v51⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 h_v45 dropping h_v46 h_v50 hinv42 s42 v46 v50
  store_step with Store.apply_rep s43 v45 v51 _ _ hinv43 h64 h_v45 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s44, hinv44, h_v52⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 dropping h_v45 h_v51 hinv43 s43 v45 v51
  store_step with Store.apply_rep s44 v52 v2 _ _ hinv44 h64 h_v52 h_v2 (by ns_tac) (by ns_tac) as ⟨v53, s45, hinv45, h_v53⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v44 dropping h_v52 hinv44 s44 v52
  store_step with Store.apply_rep s45 v44 v53 _ _ hinv45 h64 h_v44 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s46, hinv46, h_v54⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 dropping h_v44 h_v53 hinv45 s45 v44 v53
  store_step with CtorSpec.eo_and.constant s46 hinv46 h64 as ⟨v55, s47, hinv47, h_v55⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 dropping hinv46 s46
  store_step with CtorSpec.eo_forall.constant s47 hinv47 h64 as ⟨v56, s48, hinv48, h_v56⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 dropping hinv47 s47
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s48 hinv48 h64 as ⟨v57, s49, hinv49, h_v57⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 dropping hinv48 s48
  step as ⟨e_v58, he_v58⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s49 _ _ rfl hinv49 h64 as ⟨v58, s50, hinv50, h_v58⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v57 dropping hinv49 s49
  replace h_v58 := Represents.rep_of_eq h_v58 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v58]; decide)
  store_step with CtorSpec.eo_Int.constant s50 hinv50 h64 as ⟨v59, s51, hinv51, h_v59⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v57 h_v58 dropping he_v58 hinv50 e_v58 s50
  step as ⟨e_v60, he_v60⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s51 e_v60 (by rw [he_v60]; rfl) h_v58 h_v59 hinv51 h64 as ⟨v60, s52, hinv52, h_v60⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v57 dropping h_v58 h_v59 he_v60 hinv51 e_v60 s51 v58 v59
  store_step with Store.apply_rep s52 v57 v60 _ _ hinv52 h64 h_v57 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s53, hinv53, h_v61⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 dropping h_v57 h_v60 hinv52 s52 v57 v60
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s53 hinv53 h64 as ⟨v62, s54, hinv54, h_v62⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 dropping hinv53 s53
  step as ⟨e_v63, he_v63⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s54 _ _ rfl hinv54 h64 as ⟨v63, s55, hinv55, h_v63⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 h_v62 dropping hinv54 s54
  replace h_v63 := Represents.rep_of_eq h_v63 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v63]; decide)
  store_step with CtorSpec.eo_Int.constant s55 hinv55 h64 as ⟨v64, s56, hinv56, h_v64⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 h_v62 h_v63 dropping he_v63 hinv55 e_v63 s55
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s56 e_v65 (by rw [he_v65]; rfl) h_v63 h_v64 hinv56 h64 as ⟨v65, s57, hinv57, h_v65⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 h_v62 dropping h_v63 h_v64 he_v65 hinv56 e_v65 s56 v63 v64
  store_step with Store.apply_rep s57 v62 v65 _ _ hinv57 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s58, hinv58, h_v66⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 dropping h_v62 h_v65 hinv57 s57 v62 v65
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s58 hinv58 h64 as ⟨v67, s59, hinv59, h_v67⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 h_v66 dropping hinv58 s58
  store_step with Store.apply_rep s59 v66 v67 _ _ hinv59 h64 h_v66 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s60, hinv60, h_v68⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 h_v61 dropping h_v66 h_v67 hinv59 s59 v66 v67
  store_step with Store.apply_rep s60 v61 v68 _ _ hinv60 h64 h_v61 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s61, hinv61, h_v69⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v56 dropping h_v61 h_v68 hinv60 s60 v61 v68
  store_step with Store.apply_rep s61 v56 v69 _ _ hinv61 h64 h_v56 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s62, hinv62, h_v70⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 dropping h_v56 h_v69 hinv61 s61 v56 v69
  store_step with CtorSpec.eo_or.constant s62 hinv62 h64 as ⟨v71, s63, hinv63, h_v71⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 dropping hinv62 s62
  store_step with CtorSpec.eo_not.constant s63 hinv63 h64 as ⟨v72, s64, hinv64, h_v72⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 dropping hinv63 s63
  store_step with CtorSpec.eo__3e_3d.constant s64 hinv64 h64 as ⟨v73, s65, hinv65, h_v73⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 h_v72 dropping hinv64 s64
  step as ⟨e_v74, he_v74⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s65 _ _ rfl hinv65 h64 as ⟨v74, s66, hinv66, h_v74⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 h_v72 h_v73 dropping hinv65 s65
  replace h_v74 := Represents.rep_of_eq h_v74 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v74]; decide)
  store_step with CtorSpec.eo_Int.constant s66 hinv66 h64 as ⟨v75, s67, hinv67, h_v75⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 h_v72 h_v73 h_v74 dropping he_v74 hinv66 e_v74 s66
  step as ⟨e_v76, he_v76⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s67 e_v76 (by rw [he_v76]; rfl) h_v74 h_v75 hinv67 h64 as ⟨v76, s68, hinv68, h_v76⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 h_v72 h_v73 dropping h_v74 h_v75 he_v76 hinv67 e_v76 s67 v74 v75
  store_step with Store.apply_rep s68 v73 v76 _ _ hinv68 h64 h_v73 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s69, hinv69, h_v77⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 h_v72 dropping h_v73 h_v76 hinv68 s68 v73 v76
  store_step with Store.apply_rep s69 v77 v2 _ _ hinv69 h64 h_v77 h_v2 (by ns_tac) (by ns_tac) as ⟨v78, s70, hinv70, h_v78⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 h_v72 dropping h_v77 hinv69 s69 v77
  store_step with Store.apply_rep s70 v72 v78 _ _ hinv70 h64 h_v72 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s71, hinv71, h_v79⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v71 dropping h_v72 h_v78 hinv70 s70 v72 v78
  store_step with Store.apply_rep s71 v71 v79 _ _ hinv71 h64 h_v71 h_v79 (by ns_tac) (by ns_tac) as ⟨v80, s72, hinv72, h_v80⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 dropping h_v71 h_v79 hinv71 s71 v71 v79
  store_step with CtorSpec.eo_or.constant s72 hinv72 h64 as ⟨v81, s73, hinv73, h_v81⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 dropping hinv72 s72
  store_step with CtorSpec.eo_not.constant s73 hinv73 h64 as ⟨v82, s74, hinv74, h_v82⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 dropping hinv73 s73
  store_step with CtorSpec.eo__3c.constant s74 hinv74 h64 as ⟨v83, s75, hinv75, h_v83⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 dropping hinv74 s74
  step as ⟨e_v84, he_v84⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s75 _ _ rfl hinv75 h64 as ⟨v84, s76, hinv76, h_v84⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v83 dropping hinv75 s75
  replace h_v84 := Represents.rep_of_eq h_v84 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v84]; decide)
  store_step with CtorSpec.eo_Int.constant s76 hinv76 h64 as ⟨v85, s77, hinv77, h_v85⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v83 h_v84 dropping he_v84 hinv76 e_v84 s76
  step as ⟨e_v86, he_v86⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s77 e_v86 (by rw [he_v86]; rfl) h_v84 h_v85 hinv77 h64 as ⟨v86, s78, hinv78, h_v86⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v83 dropping h_v84 h_v85 he_v86 hinv77 e_v86 s77 v84 v85
  store_step with Store.apply_rep s78 v83 v86 _ _ hinv78 h64 h_v83 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s79, hinv79, h_v87⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 dropping h_v83 h_v86 hinv78 s78 v83 v86
  store_step with CtorSpec.eo_ite.constant s79 hinv79 h64 as ⟨v88, s80, hinv80, h_v88⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 dropping hinv79 s79
  store_step with CtorSpec.eo__3d.constant s80 hinv80 h64 as ⟨v89, s81, hinv81, h_v89⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 dropping hinv80 s80
  store_step with CtorSpec.eo__40purify.constant s81 hinv81 h64 as ⟨v90, s82, hinv82, h_v90⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v89 dropping hinv81 s81
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s82 hinv82 h64 as ⟨v91, s83, hinv83, h_v91⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v89 h_v90 dropping hinv82 s82
  store_step with Store.apply_rep s83 v91 v8 _ _ hinv83 h64 h_v91 h_v8 (by ns_tac) (by ns_tac) as ⟨v92, s84, hinv84, h_v92⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v89 h_v90 dropping h_v91 hinv83 s83 v91
  store_step with Store.apply_rep s84 v92 v5 _ _ hinv84 h64 h_v92 h_v5 (by ns_tac) (by ns_tac) as ⟨v93, s85, hinv85, h_v93⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v89 h_v90 dropping h_v92 hinv84 s84 v92
  store_step with Store.apply_rep s85 v93 v2 _ _ hinv85 h64 h_v93 h_v2 (by ns_tac) (by ns_tac) as ⟨v94, s86, hinv86, h_v94⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v89 h_v90 dropping h_v93 hinv85 s85 v93
  store_step with Store.apply_rep s86 v90 v94 _ _ hinv86 h64 h_v90 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s87, hinv87, h_v95⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v89 dropping h_v90 h_v94 hinv86 s86 v90 v94
  store_step with Store.apply_rep s87 v89 v95 _ _ hinv87 h64 h_v89 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s88, hinv88, h_v96⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 dropping h_v89 h_v95 hinv87 s87 v89 v95
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s88 1#u32 (-1) (by rfl) hinv88 h64 as ⟨v97, s89, hinv89, h_v97⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 h_v96 dropping hinv88 s88
  store_step with Store.apply_rep s89 v96 v97 _ _ hinv89 h64 h_v96 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s90, hinv90, h_v98⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v88 dropping h_v96 h_v97 hinv89 s89 v96 v97
  store_step with Store.apply_rep s90 v88 v98 _ _ hinv90 h64 h_v88 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s91, hinv91, h_v99⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 dropping h_v88 h_v98 hinv90 s90 v88 v98
  store_step with CtorSpec.eo_str_2elen.constant s91 hinv91 h64 as ⟨v100, s92, hinv92, h_v100⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v99 dropping hinv91 s91
  store_step with Store.apply_rep s92 v100 v8 _ _ hinv92 h64 h_v100 h_v8 (by ns_tac) (by ns_tac) as ⟨v101, s93, hinv93, h_v101⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v99 dropping h_v100 hinv92 s92 v100
  store_step with Store.apply_rep s93 v99 v101 _ _ hinv93 h64 h_v99 h_v101 (by ns_tac) (by ns_tac) as ⟨v102, s94, hinv94, h_v102⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 dropping h_v101 h_v99 hinv93 s93 v101 v99
  store_step with CtorSpec.eo__40purify.constant s94 hinv94 h64 as ⟨v103, s95, hinv95, h_v103⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v102 dropping hinv94 s94
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s95 hinv95 h64 as ⟨v104, s96, hinv96, h_v104⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v102 h_v103 dropping hinv95 s95
  store_step with Store.apply_rep s96 v104 v8 _ _ hinv96 h64 h_v104 h_v8 (by ns_tac) (by ns_tac) as ⟨v105, s97, hinv97, h_v105⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v102 h_v103 dropping h_v104 hinv96 s96 v104
  store_step with Store.apply_rep s97 v105 v5 _ _ hinv97 h64 h_v105 h_v5 (by ns_tac) (by ns_tac) as ⟨v106, s98, hinv98, h_v106⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v102 h_v103 dropping h_v105 hinv97 s97 v105
  store_step with Store.apply_rep s98 v106 v2 _ _ hinv98 h64 h_v106 h_v2 (by ns_tac) (by ns_tac) as ⟨v107, s99, hinv99, h_v107⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v102 h_v103 dropping h_v106 hinv98 s98 v106
  store_step with Store.apply_rep s99 v103 v107 _ _ hinv99 h64 h_v103 h_v107 (by ns_tac) (by ns_tac) as ⟨v108, s100, hinv100, h_v108⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 h_v102 dropping h_v103 h_v107 hinv99 s99 v103 v107
  store_step with Store.apply_rep s100 v102 v108 _ _ hinv100 h64 h_v102 h_v108 (by ns_tac) (by ns_tac) as ⟨v109, s101, hinv101, h_v109⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 h_v87 dropping h_v102 h_v108 hinv100 s100 v102 v108
  store_step with Store.apply_rep s101 v87 v109 _ _ hinv101 h64 h_v87 h_v109 (by ns_tac) (by ns_tac) as ⟨v110, s102, hinv102, h_v110⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 h_v82 dropping h_v109 h_v87 hinv101 s101 v109 v87
  store_step with Store.apply_rep s102 v82 v110 _ _ hinv102 h64 h_v82 h_v110 (by ns_tac) (by ns_tac) as ⟨v111, s103, hinv103, h_v111⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v81 dropping h_v110 h_v82 hinv102 s102 v110 v82
  store_step with Store.apply_rep s103 v81 v111 _ _ hinv103 h64 h_v81 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s104, hinv104, h_v112⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 dropping h_v111 h_v81 hinv103 s103 v111 v81
  store_step with CtorSpec.eo_or.constant s104 hinv104 h64 as ⟨v113, s105, hinv105, h_v113⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 dropping hinv104 s104
  store_step with CtorSpec.eo_not.constant s105 hinv105 h64 as ⟨v114, s106, hinv106, h_v114⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 dropping hinv105 s105
  store_step with CtorSpec.eo__3e.constant s106 hinv106 h64 as ⟨v115, s107, hinv107, h_v115⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 dropping hinv106 s106
  step as ⟨e_v116, he_v116⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s107 _ _ rfl hinv107 h64 as ⟨v116, s108, hinv108, h_v116⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 h_v115 dropping hinv107 s107
  replace h_v116 := Represents.rep_of_eq h_v116 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_length")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v116]; decide)
  store_step with CtorSpec.eo_Int.constant s108 hinv108 h64 as ⟨v117, s109, hinv109, h_v117⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 h_v115 h_v116 dropping he_v116 hinv108 e_v116 s108
  step as ⟨e_v118, he_v118⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s109 e_v118 (by rw [he_v118]; rfl) h_v116 h_v117 hinv109 h64 as ⟨v118, s110, hinv110, h_v118⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 h_v115 dropping h_v116 h_v117 he_v118 hinv109 e_v118 s109 v116 v117
  store_step with Store.apply_rep s110 v115 v118 _ _ hinv110 h64 h_v115 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s111, hinv111, h_v119⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 dropping h_v115 h_v118 hinv110 s110 v115 v118
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s111 0#u32 (0) (by rfl) hinv111 h64 as ⟨v120, s112, hinv112, h_v120⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 h_v119 dropping hinv111 s111
  store_step with Store.apply_rep s112 v119 v120 _ _ hinv112 h64 h_v119 h_v120 (by ns_tac) (by ns_tac) as ⟨v121, s113, hinv113, h_v121⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 h_v114 dropping h_v119 h_v120 hinv112 s112 v119 v120
  store_step with Store.apply_rep s113 v114 v121 _ _ hinv113 h64 h_v114 h_v121 (by ns_tac) (by ns_tac) as ⟨v122, s114, hinv114, h_v122⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v113 dropping h_v114 h_v121 hinv113 s113 v114 v121
  store_step with Store.apply_rep s114 v113 v122 _ _ hinv114 h64 h_v113 h_v122 (by ns_tac) (by ns_tac) as ⟨v123, s115, hinv115, h_v123⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 dropping h_v113 h_v122 hinv114 s114 v113 v122
  store_step with CtorSpec.eo_or.constant s115 hinv115 h64 as ⟨v124, s116, hinv116, h_v124⟩ growing hG carrying h_v2 h_v5 h_v8 h_v38 h_v54 h_v55 h_v70 h_v80 h_v112 h_v123 dropping hinv115 s115
  tail_step_some with case_11_eo__24str_5freduction_5fpred_more_268 n ih s116 v8 v124 v5 v123 v112 v80 v70 v55 v2 v54 v38 hinv116 h64 (hG.rem hrem) h_v8 h_v124 h_v5 h_v123 h_v112 h_v80 h_v70 h_v55 h_v2 h_v54 h_v38 hn_v8 hn_v5 (by ns_tac) (by ns_tac) (by ns_tac) (by ns_tac) hn_v2 (by ns_tac) (by ns_tac) unfolding more_268_eo__24str_5freduction_5fpred as ⟨v274, s266, hinv266, h_v274⟩ growing hG
  case_done hinv266 hG with h_v274 in EoCases.__str_reduction_pred.case_11 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 11 of `$str_reduction_pred`, called behind the test of its first pattern. -/
theorem try_11_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_11_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_11_eo__24str_5freduction_5fpred
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eindexof_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof_re) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_reduction_pred.case_11
  · simp only [ite_true]
    exact case_11_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 4380000 in
theorem case_12_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_12_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_12
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_12
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_12
  store_step with CtorSpec.eo_ite.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo__40purify.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v11 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v13 v5 _ _ hinv8 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v11 h_v12 dropping h_v13 hinv8 s8 v13
  store_step with Store.apply_rep s9 v14 v2 _ _ hinv9 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v11 h_v12 dropping h_v14 hinv9 s9 v14
  store_step with Store.apply_rep s10 v12 v15 _ _ hinv10 h64 h_v12 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v12 h_v15 hinv10 s10 v12 v15
  store_step with Store.apply_rep s11 v11 v16 _ _ hinv11 h64 h_v11 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v16 hinv11 s11 v11 v16
  store_step with CtorSpec.eo_not.constant s12 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v17 dropping hinv12 s12
  store_step with CtorSpec.eo_forall.constant s13 hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 dropping hinv13 s13
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s14 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 dropping hinv14 s14
  step as ⟨e_v21, he_v21⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s15 _ _ rfl hinv15 h64 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 h_v20 dropping hinv15 s15
  replace h_v21 := Represents.rep_of_eq h_v21 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v21]; decide)
  store_step with CtorSpec.eo_Int.constant s16 hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 h_v20 h_v21 dropping he_v21 hinv16 e_v21 s16
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s17 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv17 h64 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 h_v20 dropping h_v21 h_v22 he_v23 hinv17 e_v23 s17 v21 v22
  store_step with Store.apply_rep s18 v20 v23 _ _ hinv18 h64 h_v20 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 dropping h_v20 h_v23 hinv18 s18 v20 v23
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s19 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 h_v24 dropping hinv19 s19
  store_step with Store.apply_rep s20 v24 v25 _ _ hinv20 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v19 dropping h_v24 h_v25 hinv20 s20 v24 v25
  store_step with Store.apply_rep s21 v19 v26 _ _ hinv21 h64 h_v19 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 dropping h_v19 h_v26 hinv21 s21 v19 v26
  store_step with CtorSpec.eo_or.constant s22 hinv22 h64 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 dropping hinv22 s22
  store_step with CtorSpec.eo_not.constant s23 hinv23 h64 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 dropping hinv23 s23
  store_step with CtorSpec.eo__3e_3d.constant s24 hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 dropping hinv24 s24
  step as ⟨e_v31, he_v31⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s25 _ _ rfl hinv25 h64 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 h_v30 dropping hinv25 s25
  replace h_v31 := Represents.rep_of_eq h_v31 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v31]; decide)
  store_step with CtorSpec.eo_Int.constant s26 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 h_v30 h_v31 dropping he_v31 hinv26 e_v31 s26
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s27 e_v33 (by rw [he_v33]; rfl) h_v31 h_v32 hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 h_v30 dropping h_v31 h_v32 he_v33 hinv27 e_v33 s27 v31 v32
  store_step with Store.apply_rep s28 v30 v33 _ _ hinv28 h64 h_v30 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 dropping h_v30 h_v33 hinv28 s28 v30 v33
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by rfl) hinv29 h64 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 h_v34 dropping hinv29 s29
  store_step with Store.apply_rep s30 v34 v35 _ _ hinv30 h64 h_v34 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 h_v29 dropping h_v34 h_v35 hinv30 s30 v34 v35
  store_step with Store.apply_rep s31 v29 v36 _ _ hinv31 h64 h_v29 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v28 dropping h_v29 h_v36 hinv31 s31 v29 v36
  store_step with Store.apply_rep s32 v28 v37 _ _ hinv32 h64 h_v28 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 dropping h_v28 h_v37 hinv32 s32 v28 v37
  store_step with CtorSpec.eo_or.constant s33 hinv33 h64 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 dropping hinv33 s33
  store_step with CtorSpec.eo_not.constant s34 hinv34 h64 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 dropping hinv34 s34
  store_step with CtorSpec.eo__3c_3d.constant s35 hinv35 h64 as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 dropping hinv35 s35
  step as ⟨e_v42, he_v42⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s36 _ _ rfl hinv36 h64 as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 h_v41 dropping hinv36 s36
  replace h_v42 := Represents.rep_of_eq h_v42 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v42]; decide)
  store_step with CtorSpec.eo_Int.constant s37 hinv37 h64 as ⟨v43, s38, hinv38, h_v43⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 h_v41 h_v42 dropping he_v42 hinv37 e_v42 s37
  step as ⟨e_v44, he_v44⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s38 e_v44 (by rw [he_v44]; rfl) h_v42 h_v43 hinv38 h64 as ⟨v44, s39, hinv39, h_v44⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 h_v41 dropping h_v42 h_v43 he_v44 hinv38 e_v44 s38 v42 v43
  store_step with Store.apply_rep s39 v41 v44 _ _ hinv39 h64 h_v41 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s40, hinv40, h_v45⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 dropping h_v41 h_v44 hinv39 s39 v41 v44
  store_step with CtorSpec.eo_str_2elen.constant s40 hinv40 h64 as ⟨v46, s41, hinv41, h_v46⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 h_v45 dropping hinv40 s40
  store_step with Store.apply_rep s41 v46 v5 _ _ hinv41 h64 h_v46 h_v5 (by ns_tac) (by ns_tac) as ⟨v47, s42, hinv42, h_v47⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 h_v45 dropping h_v46 hinv41 s41 v46
  store_step with Store.apply_rep s42 v45 v47 _ _ hinv42 h64 h_v45 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s43, hinv43, h_v48⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 h_v40 dropping h_v45 h_v47 hinv42 s42 v45 v47
  store_step with Store.apply_rep s43 v40 v48 _ _ hinv43 h64 h_v40 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s44, hinv44, h_v49⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v39 dropping h_v40 h_v48 hinv43 s43 v40 v48
  store_step with Store.apply_rep s44 v39 v49 _ _ hinv44 h64 h_v39 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s45, hinv45, h_v50⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 dropping h_v39 h_v49 hinv44 s44 v39 v49
  store_step with CtorSpec.eo_or.constant s45 hinv45 h64 as ⟨v51, s46, hinv46, h_v51⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 dropping hinv45 s45
  store_step with CtorSpec.eo_not.constant s46 hinv46 h64 as ⟨v52, s47, hinv47, h_v52⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 dropping hinv46 s46
  store_step with CtorSpec.eo__3c_3d.constant s47 hinv47 h64 as ⟨v53, s48, hinv48, h_v53⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 dropping hinv47 s47
  step as ⟨e_v54, he_v54⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s48 _ _ rfl hinv48 h64 as ⟨v54, s49, hinv49, h_v54⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 h_v53 dropping hinv48 s48
  replace h_v54 := Represents.rep_of_eq h_v54 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v54]; decide)
  store_step with CtorSpec.eo_Int.constant s49 hinv49 h64 as ⟨v55, s50, hinv50, h_v55⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 h_v53 h_v54 dropping he_v54 hinv49 e_v54 s49
  step as ⟨e_v56, he_v56⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s50 e_v56 (by rw [he_v56]; rfl) h_v54 h_v55 hinv50 h64 as ⟨v56, s51, hinv51, h_v56⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 h_v53 dropping h_v54 h_v55 he_v56 hinv50 e_v56 s50 v54 v55
  store_step with Store.apply_rep s51 v53 v56 _ _ hinv51 h64 h_v53 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s52, hinv52, h_v57⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 dropping h_v53 h_v56 hinv51 s51 v53 v56
  store_step with CtorSpec.eo_str_2elen.constant s52 hinv52 h64 as ⟨v58, s53, hinv53, h_v58⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 h_v57 dropping hinv52 s52
  store_step with Store.apply_rep s53 v58 v2 _ _ hinv53 h64 h_v58 h_v2 (by ns_tac) (by ns_tac) as ⟨v59, s54, hinv54, h_v59⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 h_v57 dropping h_v58 hinv53 s53 v58
  store_step with Store.apply_rep s54 v57 v59 _ _ hinv54 h64 h_v57 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s55, hinv55, h_v60⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 h_v52 dropping h_v57 h_v59 hinv54 s54 v57 v59
  store_step with Store.apply_rep s55 v52 v60 _ _ hinv55 h64 h_v52 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s56, hinv56, h_v61⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v51 dropping h_v52 h_v60 hinv55 s55 v52 v60
  store_step with Store.apply_rep s56 v51 v61 _ _ hinv56 h64 h_v51 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s57, hinv57, h_v62⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 dropping h_v51 h_v61 hinv56 s56 v51 v61
  store_step with CtorSpec.eo_or.constant s57 hinv57 h64 as ⟨v63, s58, hinv58, h_v63⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 dropping hinv57 s57
  store_step with CtorSpec.eo_not.constant s58 hinv58 h64 as ⟨v64, s59, hinv59, h_v64⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 dropping hinv58 s58
  store_step with CtorSpec.eo__3d.constant s59 hinv59 h64 as ⟨v65, s60, hinv60, h_v65⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 dropping hinv59 s59
  store_step with CtorSpec.eo_str_2esubstr.constant s60 hinv60 h64 as ⟨v66, s61, hinv61, h_v66⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 dropping hinv60 s60
  store_step with Store.apply_rep s61 v66 v5 _ _ hinv61 h64 h_v66 h_v5 (by ns_tac) (by ns_tac) as ⟨v67, s62, hinv62, h_v67⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 dropping h_v66 hinv61 s61 v66
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s62 0#u32 (0) (by rfl) hinv62 h64 as ⟨v68, s63, hinv63, h_v68⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 h_v67 dropping hinv62 s62
  store_step with Store.apply_rep s63 v67 v68 _ _ hinv63 h64 h_v67 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s64, hinv64, h_v69⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 dropping h_v67 h_v68 hinv63 s63 v67 v68
  step as ⟨e_v70, he_v70⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s64 _ _ rfl hinv64 h64 as ⟨v70, s65, hinv65, h_v70⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 h_v69 dropping hinv64 s64
  replace h_v70 := Represents.rep_of_eq h_v70 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v70]; decide)
  store_step with CtorSpec.eo_Int.constant s65 hinv65 h64 as ⟨v71, s66, hinv66, h_v71⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 h_v69 h_v70 dropping he_v70 hinv65 e_v70 s65
  step as ⟨e_v72, he_v72⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s66 e_v72 (by rw [he_v72]; rfl) h_v70 h_v71 hinv66 h64 as ⟨v72, s67, hinv67, h_v72⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 h_v69 dropping h_v70 h_v71 he_v72 hinv66 e_v72 s66 v70 v71
  store_step with Store.apply_rep s67 v69 v72 _ _ hinv67 h64 h_v69 h_v72 (by ns_tac) (by ns_tac) as ⟨v73, s68, hinv68, h_v73⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v65 dropping h_v69 h_v72 hinv67 s67 v69 v72
  store_step with Store.apply_rep s68 v65 v73 _ _ hinv68 h64 h_v65 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s69, hinv69, h_v74⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 dropping h_v65 h_v73 hinv68 s68 v65 v73
  store_step with CtorSpec.eo_str_2esubstr.constant s69 hinv69 h64 as ⟨v75, s70, hinv70, h_v75⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 dropping hinv69 s69
  store_step with Store.apply_rep s70 v75 v2 _ _ hinv70 h64 h_v75 h_v2 (by ns_tac) (by ns_tac) as ⟨v76, s71, hinv71, h_v76⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 dropping h_v75 hinv70 s70 v75
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by rfl) hinv71 h64 as ⟨v77, s72, hinv72, h_v77⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 h_v76 dropping hinv71 s71
  store_step with Store.apply_rep s72 v76 v77 _ _ hinv72 h64 h_v76 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s73, hinv73, h_v78⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 dropping h_v76 h_v77 hinv72 s72 v76 v77
  step as ⟨e_v79, he_v79⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s73 _ _ rfl hinv73 h64 as ⟨v79, s74, hinv74, h_v79⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 h_v78 dropping hinv73 s73
  replace h_v79 := Represents.rep_of_eq h_v79 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v79]; decide)
  store_step with CtorSpec.eo_Int.constant s74 hinv74 h64 as ⟨v80, s75, hinv75, h_v80⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 h_v78 h_v79 dropping he_v79 hinv74 e_v79 s74
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s75 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv75 h64 as ⟨v81, s76, hinv76, h_v81⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 h_v78 dropping h_v79 h_v80 he_v81 hinv75 e_v81 s75 v79 v80
  store_step with Store.apply_rep s76 v78 v81 _ _ hinv76 h64 h_v78 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s77, hinv77, h_v82⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 h_v74 dropping h_v78 h_v81 hinv76 s76 v78 v81
  store_step with Store.apply_rep s77 v74 v82 _ _ hinv77 h64 h_v74 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s78, hinv78, h_v83⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 h_v64 dropping h_v74 h_v82 hinv77 s77 v74 v82
  store_step with Store.apply_rep s78 v64 v83 _ _ hinv78 h64 h_v64 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s79, hinv79, h_v84⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v63 dropping h_v64 h_v83 hinv78 s78 v64 v83
  store_step with Store.apply_rep s79 v63 v84 _ _ hinv79 h64 h_v63 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s80, hinv80, h_v85⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 dropping h_v63 h_v84 hinv79 s79 v63 v84
  store_step with CtorSpec.eo_or.constant s80 hinv80 h64 as ⟨v86, s81, hinv81, h_v86⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 dropping hinv80 s80
  store_step with CtorSpec.eo_ite.constant s81 hinv81 h64 as ⟨v87, s82, hinv82, h_v87⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 dropping hinv81 s81
  store_step with CtorSpec.eo__40purify.constant s82 hinv82 h64 as ⟨v88, s83, hinv83, h_v88⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v87 dropping hinv82 s82
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s83 hinv83 h64 as ⟨v89, s84, hinv84, h_v89⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v87 h_v88 dropping hinv83 s83
  store_step with Store.apply_rep s84 v89 v5 _ _ hinv84 h64 h_v89 h_v5 (by ns_tac) (by ns_tac) as ⟨v90, s85, hinv85, h_v90⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v87 h_v88 dropping h_v89 hinv84 s84 v89
  store_step with Store.apply_rep s85 v90 v2 _ _ hinv85 h64 h_v90 h_v2 (by ns_tac) (by ns_tac) as ⟨v91, s86, hinv86, h_v91⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v87 h_v88 dropping h_v90 hinv85 s85 v90
  store_step with Store.apply_rep s86 v88 v91 _ _ hinv86 h64 h_v88 h_v91 (by ns_tac) (by ns_tac) as ⟨v92, s87, hinv87, h_v92⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v87 dropping h_v88 h_v91 hinv86 s86 v88 v91
  store_step with Store.apply_rep s87 v87 v92 _ _ hinv87 h64 h_v87 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s88, hinv88, h_v93⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 dropping h_v87 h_v92 hinv87 s87 v87 v92
  store_step with CtorSpec.eo__3e_3d.constant s88 hinv88 h64 as ⟨v94, s89, hinv89, h_v94⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 dropping hinv88 s88
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s89 hinv89 h64 as ⟨v95, s90, hinv90, h_v95⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 dropping hinv89 s89
  store_step with CtorSpec.eo_str_2esubstr.constant s90 hinv90 h64 as ⟨v96, s91, hinv91, h_v96⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 dropping hinv90 s90
  store_step with Store.apply_rep s91 v96 v5 _ _ hinv91 h64 h_v96 h_v5 (by ns_tac) (by ns_tac) as ⟨v97, s92, hinv92, h_v97⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 dropping h_v96 hinv91 s91 v96
  step as ⟨e_v98, he_v98⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s92 _ _ rfl hinv92 h64 as ⟨v98, s93, hinv93, h_v98⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 h_v97 dropping hinv92 s92
  replace h_v98 := Represents.rep_of_eq h_v98 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v98]; decide)
  store_step with CtorSpec.eo_Int.constant s93 hinv93 h64 as ⟨v99, s94, hinv94, h_v99⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 h_v97 h_v98 dropping he_v98 hinv93 e_v98 s93
  step as ⟨e_v100, he_v100⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s94 e_v100 (by rw [he_v100]; rfl) h_v98 h_v99 hinv94 h64 as ⟨v100, s95, hinv95, h_v100⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 h_v97 dropping h_v98 h_v99 he_v100 hinv94 e_v100 s94 v98 v99
  store_step with Store.apply_rep s95 v97 v100 _ _ hinv95 h64 h_v97 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s96, hinv96, h_v101⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 dropping h_v100 h_v97 hinv95 s95 v100 v97
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s96 1#u32 (1) (by rfl) hinv96 h64 as ⟨v102, s97, hinv97, h_v102⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 h_v101 dropping hinv96 s96
  store_step with Store.apply_rep s97 v101 v102 _ _ hinv97 h64 h_v101 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s98, hinv98, h_v103⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 h_v95 dropping h_v101 h_v102 hinv97 s97 v101 v102
  store_step with Store.apply_rep s98 v95 v103 _ _ hinv98 h64 h_v95 h_v103 (by ns_tac) (by ns_tac) as ⟨v104, s99, hinv99, h_v104⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v94 dropping h_v103 h_v95 hinv98 s98 v103 v95
  store_step with Store.apply_rep s99 v94 v104 _ _ hinv99 h64 h_v94 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s100, hinv100, h_v105⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 dropping h_v104 h_v94 hinv99 s99 v104 v94
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s100 hinv100 h64 as ⟨v106, s101, hinv101, h_v106⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 dropping hinv100 s100
  store_step with CtorSpec.eo_str_2esubstr.constant s101 hinv101 h64 as ⟨v107, s102, hinv102, h_v107⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 dropping hinv101 s101
  store_step with Store.apply_rep s102 v107 v2 _ _ hinv102 h64 h_v107 h_v2 (by ns_tac) (by ns_tac) as ⟨v108, s103, hinv103, h_v108⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 dropping h_v107 hinv102 s102 v107
  step as ⟨e_v109, he_v109⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s103 _ _ rfl hinv103 h64 as ⟨v109, s104, hinv104, h_v109⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 h_v108 dropping hinv103 s103
  replace h_v109 := Represents.rep_of_eq h_v109 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v109]; decide)
  store_step with CtorSpec.eo_Int.constant s104 hinv104 h64 as ⟨v110, s105, hinv105, h_v110⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 h_v108 h_v109 dropping he_v109 hinv104 e_v109 s104
  step as ⟨e_v111, he_v111⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s105 e_v111 (by rw [he_v111]; rfl) h_v109 h_v110 hinv105 h64 as ⟨v111, s106, hinv106, h_v111⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 h_v108 dropping h_v109 h_v110 he_v111 hinv105 e_v111 s105 v109 v110
  store_step with Store.apply_rep s106 v108 v111 _ _ hinv106 h64 h_v108 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s107, hinv107, h_v112⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 dropping h_v108 h_v111 hinv106 s106 v108 v111
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s107 1#u32 (1) (by rfl) hinv107 h64 as ⟨v113, s108, hinv108, h_v113⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 h_v112 dropping hinv107 s107
  store_step with Store.apply_rep s108 v112 v113 _ _ hinv108 h64 h_v112 h_v113 (by ns_tac) (by ns_tac) as ⟨v114, s109, hinv109, h_v114⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 h_v106 dropping h_v112 h_v113 hinv108 s108 v112 v113
  store_step with Store.apply_rep s109 v106 v114 _ _ hinv109 h64 h_v106 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s110, hinv110, h_v115⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 h_v105 dropping h_v106 h_v114 hinv109 s109 v106 v114
  store_step with Store.apply_rep s110 v105 v115 _ _ hinv110 h64 h_v105 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s111, hinv111, h_v116⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v93 dropping h_v105 h_v115 hinv110 s110 v105 v115
  store_step with Store.apply_rep s111 v93 v116 _ _ hinv111 h64 h_v93 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s112, hinv112, h_v117⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 dropping h_v116 h_v93 hinv111 s111 v116 v93
  store_step with CtorSpec.eo__3e_3d.constant s112 hinv112 h64 as ⟨v118, s113, hinv113, h_v118⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 dropping hinv112 s112
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s113 hinv113 h64 as ⟨v119, s114, hinv114, h_v119⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 dropping hinv113 s113
  store_step with CtorSpec.eo_str_2esubstr.constant s114 hinv114 h64 as ⟨v120, s115, hinv115, h_v120⟩ growing hG carrying h_v2 h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 dropping hinv114 s114
  store_step with Store.apply_rep s115 v120 v2 _ _ hinv115 h64 h_v120 h_v2 (by ns_tac) (by ns_tac) as ⟨v121, s116, hinv116, h_v121⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 dropping h_v120 h_v2 hinv115 s115 v120 v2
  step as ⟨e_v122, he_v122⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s116 _ _ rfl hinv116 h64 as ⟨v122, s117, hinv117, h_v122⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 h_v121 dropping hinv116 s116
  replace h_v122 := Represents.rep_of_eq h_v122 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v122]; decide)
  store_step with CtorSpec.eo_Int.constant s117 hinv117 h64 as ⟨v123, s118, hinv118, h_v123⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 h_v121 h_v122 dropping he_v122 hinv117 e_v122 s117
  step as ⟨e_v124, he_v124⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s118 e_v124 (by rw [he_v124]; rfl) h_v122 h_v123 hinv118 h64 as ⟨v124, s119, hinv119, h_v124⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 h_v121 dropping h_v122 h_v123 he_v124 hinv118 e_v124 s118 v122 v123
  store_step with Store.apply_rep s119 v121 v124 _ _ hinv119 h64 h_v121 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s120, hinv120, h_v125⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 dropping h_v121 h_v124 hinv119 s119 v121 v124
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s120 1#u32 (1) (by rfl) hinv120 h64 as ⟨v126, s121, hinv121, h_v126⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 h_v125 dropping hinv120 s120
  store_step with Store.apply_rep s121 v125 v126 _ _ hinv121 h64 h_v125 h_v126 (by ns_tac) (by ns_tac) as ⟨v127, s122, hinv122, h_v127⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 h_v119 dropping h_v125 h_v126 hinv121 s121 v125 v126
  store_step with Store.apply_rep s122 v119 v127 _ _ hinv122 h64 h_v119 h_v127 (by ns_tac) (by ns_tac) as ⟨v128, s123, hinv123, h_v128⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v118 dropping h_v119 h_v127 hinv122 s122 v119 v127
  store_step with Store.apply_rep s123 v118 v128 _ _ hinv123 h64 h_v118 h_v128 (by ns_tac) (by ns_tac) as ⟨v129, s124, hinv124, h_v129⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 dropping h_v118 h_v128 hinv123 s123 v118 v128
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s124 hinv124 h64 as ⟨v130, s125, hinv125, h_v130⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 dropping hinv124 s124
  store_step with CtorSpec.eo_str_2esubstr.constant s125 hinv125 h64 as ⟨v131, s126, hinv126, h_v131⟩ growing hG carrying h_v5 h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 dropping hinv125 s125
  store_step with Store.apply_rep s126 v131 v5 _ _ hinv126 h64 h_v131 h_v5 (by ns_tac) (by ns_tac) as ⟨v132, s127, hinv127, h_v132⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 dropping h_v131 h_v5 hinv126 s126 v131 v5
  step as ⟨e_v133, he_v133⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s127 _ _ rfl hinv127 h64 as ⟨v133, s128, hinv128, h_v133⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 h_v132 dropping hinv127 s127
  replace h_v133 := Represents.rep_of_eq h_v133 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v133]; decide)
  store_step with CtorSpec.eo_Int.constant s128 hinv128 h64 as ⟨v134, s129, hinv129, h_v134⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 h_v132 h_v133 dropping he_v133 hinv128 e_v133 s128
  step as ⟨e_v135, he_v135⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s129 e_v135 (by rw [he_v135]; rfl) h_v133 h_v134 hinv129 h64 as ⟨v135, s130, hinv130, h_v135⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 h_v132 dropping h_v133 h_v134 he_v135 hinv129 e_v135 s129 v133 v134
  store_step with Store.apply_rep s130 v132 v135 _ _ hinv130 h64 h_v132 h_v135 (by ns_tac) (by ns_tac) as ⟨v136, s131, hinv131, h_v136⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 dropping h_v132 h_v135 hinv130 s130 v132 v135
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s131 1#u32 (1) (by rfl) hinv131 h64 as ⟨v137, s132, hinv132, h_v137⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 h_v136 dropping hinv131 s131
  store_step with Store.apply_rep s132 v136 v137 _ _ hinv132 h64 h_v136 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s133, hinv133, h_v138⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 h_v130 dropping h_v136 h_v137 hinv132 s132 v136 v137
  store_step with Store.apply_rep s133 v130 v138 _ _ hinv133 h64 h_v130 h_v138 (by ns_tac) (by ns_tac) as ⟨v139, s134, hinv134, h_v139⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 h_v129 dropping h_v130 h_v138 hinv133 s133 v130 v138
  store_step with Store.apply_rep s134 v129 v139 _ _ hinv134 h64 h_v129 h_v139 (by ns_tac) (by ns_tac) as ⟨v140, s135, hinv135, h_v140⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 h_v117 dropping h_v129 h_v139 hinv134 s134 v129 v139
  store_step with Store.apply_rep s135 v117 v140 _ _ hinv135 h64 h_v117 h_v140 (by ns_tac) (by ns_tac) as ⟨v141, s136, hinv136, h_v141⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v86 dropping h_v117 h_v140 hinv135 s135 v117 v140
  store_step with Store.apply_rep s136 v86 v141 _ _ hinv136 h64 h_v86 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s137, hinv137, h_v142⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 dropping h_v141 h_v86 hinv136 s136 v141 v86
  store_step with Store.literal_boolean_spec s137 false hinv137 h64 as ⟨v143, s138, hinv138, h_v143⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 h_v142 dropping hinv137 s137
  store_step with Store.apply_rep s138 v142 v143 _ _ hinv138 h64 h_v142 h_v143 (by ns_tac) (by ns_tac) as ⟨v144, s139, hinv139, h_v144⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 h_v85 dropping h_v142 h_v143 hinv138 s138 v142 v143
  store_step with Store.apply_rep s139 v85 v144 _ _ hinv139 h64 h_v85 h_v144 (by ns_tac) (by ns_tac) as ⟨v145, s140, hinv140, h_v145⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 h_v62 dropping h_v144 h_v85 hinv139 s139 v144 v85
  store_step with Store.apply_rep s140 v62 v145 _ _ hinv140 h64 h_v62 h_v145 (by ns_tac) (by ns_tac) as ⟨v146, s141, hinv141, h_v146⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 h_v50 dropping h_v145 h_v62 hinv140 s140 v145 v62
  store_step with Store.apply_rep s141 v50 v146 _ _ hinv141 h64 h_v50 h_v146 (by ns_tac) (by ns_tac) as ⟨v147, s142, hinv142, h_v147⟩ growing hG carrying h_v17 h_v18 h_v27 h_v38 dropping h_v146 h_v50 hinv141 s141 v146 v50
  store_step with Store.apply_rep s142 v38 v147 _ _ hinv142 h64 h_v38 h_v147 (by ns_tac) (by ns_tac) as ⟨v148, s143, hinv143, h_v148⟩ growing hG carrying h_v17 h_v18 h_v27 dropping h_v147 h_v38 hinv142 s142 v147 v38
  store_step with Store.apply_rep s143 v27 v148 _ _ hinv143 h64 h_v27 h_v148 (by ns_tac) (by ns_tac) as ⟨v149, s144, hinv144, h_v149⟩ growing hG carrying h_v17 h_v18 dropping h_v148 h_v27 hinv143 s143 v148 v27
  store_step with Store.apply_rep s144 v18 v149 _ _ hinv144 h64 h_v18 h_v149 (by ns_tac) (by ns_tac) as ⟨v150, s145, hinv145, h_v150⟩ growing hG carrying h_v17 dropping h_v149 h_v18 hinv144 s144 v149 v18
  store_step with Store.apply_rep s145 v17 v150 _ _ hinv145 h64 h_v17 h_v150 (by ns_tac) (by ns_tac) as ⟨v151, s146, hinv146, h_v151⟩ growing hG carrying dropping h_v150 h_v17 hinv145 s145 v150 v17
  case_done hinv146 hG with h_v151 in EoCases.__str_reduction_pred.case_12 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 12 of `$str_reduction_pred`, called behind the test of its first pattern. -/
theorem try_12_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_12_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_12_eo__24str_5freduction_5fpred
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_reduction_pred.case_12
  · simp only [ite_true]
    exact case_12_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 4380000 in
theorem case_13_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_13_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_13
  store_step with CtorSpec.eo_str_2eto_5flower.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_13
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with CtorSpec.eo__40purify.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2eto_5flower.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v10 v12 _ _ hinv10 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping h_v10 h_v12 hinv10 s10 v10 v12
  store_step with Store.apply_rep s11 v9 v13 _ _ hinv11 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v4 h_v8 dropping h_v13 h_v9 hinv11 s11 v13 v9
  store_step with Store.apply_rep s12 v8 v14 _ _ hinv12 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 h_v8 hinv12 s12 v14 v8
  store_step with Store.apply_rep s13 v4 v15 _ _ hinv13 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v2 dropping h_v15 h_v4 hinv13 s13 v15 v4
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv14 s14
  store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv16 s16
  step as ⟨e_v20, he_v20⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping hinv17 s17
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v20]; decide)
  store_step with CtorSpec.eo_Int.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 h_v20 dropping he_v20 hinv18 e_v20 s18
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  store_step with Store.apply_rep s20 v19 v22 _ _ hinv20 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v19 h_v22 hinv20 s20 v19 v22
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v23 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 v24 _ _ hinv22 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v23 h_v24 hinv22 s22 v23 v24
  store_step with Store.apply_rep s23 v18 v25 _ _ hinv23 h64 h_v18 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v25 hinv23 s23 v18 v25
  store_step with CtorSpec.eo_or.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_not.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo__3e_3d.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping hinv26 s26
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s27 _ _ rfl hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 h_v30 dropping he_v30 hinv28 e_v30 s28
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s29 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping h_v30 h_v31 he_v32 hinv29 e_v32 s29 v30 v31
  store_step with Store.apply_rep s30 v29 v32 _ _ hinv30 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v29 h_v32 hinv30 s30 v29 v32
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v28 v35 _ _ hinv33 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping h_v28 h_v35 hinv33 s33 v28 v35
  store_step with Store.apply_rep s34 v27 v36 _ _ hinv34 h64 h_v27 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping h_v27 h_v36 hinv34 s34 v27 v36
  store_step with CtorSpec.eo_or.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_not.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping hinv36 s36
  store_step with CtorSpec.eo__3c.constant s37 hinv37 h64 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping hinv37 s37
  step as ⟨e_v41, he_v41⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s38 _ _ rfl hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping hinv38 s38
  replace h_v41 := Represents.rep_of_eq h_v41 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v41]; decide)
  store_step with CtorSpec.eo_Int.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 h_v41 dropping he_v41 hinv39 e_v41 s39
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s40 e_v43 (by rw [he_v43]; rfl) h_v41 h_v42 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v42 he_v43 hinv40 e_v43 s40 v41 v42
  store_step with Store.apply_rep s41 v40 v43 _ _ hinv41 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v40 h_v43 hinv41 s41 v40 v43
  store_step with CtorSpec.eo_str_2elen.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping hinv42 s42
  store_step with CtorSpec.eo__40purify.constant s43 hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping hinv43 s43
  store_step with CtorSpec.eo_str_2eto_5flower.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping hinv44 s44
  store_step with Store.apply_rep s45 v47 v2 _ _ hinv45 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping h_v47 hinv45 s45 v47
  store_step with Store.apply_rep s46 v46 v48 _ _ hinv46 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping h_v46 h_v48 hinv46 s46 v46 v48
  store_step with Store.apply_rep s47 v45 v49 _ _ hinv47 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping h_v45 h_v49 hinv47 s47 v45 v49
  store_step with Store.apply_rep s48 v44 v50 _ _ hinv48 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v44 h_v50 hinv48 s48 v44 v50
  store_step with Store.apply_rep s49 v39 v51 _ _ hinv49 h64 h_v39 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping h_v39 h_v51 hinv49 s49 v39 v51
  store_step with Store.apply_rep s50 v38 v52 _ _ hinv50 h64 h_v38 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping h_v38 h_v52 hinv50 s50 v38 v52
  store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 dropping hinv51 s51
  store_step with CtorSpec.eo__3d.constant s52 hinv52 h64 as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo_str_2esubstr.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo__40purify.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2eto_5flower.constant s56 hinv56 h64 as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping hinv56 s56
  store_step with Store.apply_rep s57 v59 v2 _ _ hinv57 h64 h_v59 h_v2 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping h_v59 hinv57 s57 v59
  store_step with Store.apply_rep s58 v58 v60 _ _ hinv58 h64 h_v58 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_v58 h_v60 hinv58 s58 v58 v60
  store_step with Store.apply_rep s59 v57 v61 _ _ hinv59 h64 h_v57 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v61 hinv59 s59 v57 v61
  step as ⟨e_v63, he_v63⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s60 _ _ rfl hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping hinv60 s60
  replace h_v63 := Represents.rep_of_eq h_v63 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v63]; decide)
  store_step with CtorSpec.eo_Int.constant s61 hinv61 h64 as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 h_v63 dropping he_v63 hinv61 e_v63 s61
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s62 e_v65 (by rw [he_v65]; rfl) h_v63 h_v64 hinv62 h64 as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping h_v63 h_v64 he_v65 hinv62 e_v65 s62 v63 v64
  store_step with Store.apply_rep s63 v62 v65 _ _ hinv63 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v62 h_v65 hinv63 s63 v62 v65
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 1#u32 (1) (by rfl) hinv64 h64 as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v66 dropping hinv64 s64
  store_step with Store.apply_rep s65 v66 v67 _ _ hinv65 h64 h_v66 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v66 h_v67 hinv65 s65 v66 v67
  store_step with Store.apply_rep s66 v56 v68 _ _ hinv66 h64 h_v56 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v68 hinv66 s66 v56 v68
  store_step with Store.apply_rep s67 v55 v69 _ _ hinv67 h64 h_v55 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v55 h_v69 hinv67 s67 v55 v69
  store_step with CtorSpec.eo_ite.constant s68 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping hinv68 s68
  store_step with CtorSpec.eo_and.constant s69 hinv69 h64 as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping hinv69 s69
  store_step with CtorSpec.eo__3c_3d.constant s70 hinv70 h64 as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping hinv70 s70
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s71 65#u32 (65) (by rfl) hinv71 h64 as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v73 dropping hinv71 s71
  store_step with Store.apply_rep s72 v73 v74 _ _ hinv72 h64 h_v73 h_v74 (by ns_tac) (by ns_tac) as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v73 h_v74 hinv72 s72 v73 v74
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s73 hinv73 h64 as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping hinv73 s73
  store_step with CtorSpec.eo_str_2esubstr.constant s74 hinv74 h64 as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping hinv74 s74
  store_step with Store.apply_rep s75 v77 v2 _ _ hinv75 h64 h_v77 h_v2 (by ns_tac) (by ns_tac) as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v77 hinv75 s75 v77
  step as ⟨e_v79, he_v79⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping hinv76 s76
  replace h_v79 := Represents.rep_of_eq h_v79 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v79]; decide)
  store_step with CtorSpec.eo_Int.constant s77 hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 h_v79 dropping he_v79 hinv77 e_v79 s77
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s78 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv78 h64 as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping h_v79 h_v80 he_v81 hinv78 e_v81 s78 v79 v80
  store_step with Store.apply_rep s79 v78 v81 _ _ hinv79 h64 h_v78 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v78 h_v81 hinv79 s79 v78 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 1#u32 (1) (by rfl) hinv80 h64 as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v82 dropping hinv80 s80
  store_step with Store.apply_rep s81 v82 v83 _ _ hinv81 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v82 h_v83 hinv81 s81 v82 v83
  store_step with Store.apply_rep s82 v76 v84 _ _ hinv82 h64 h_v76 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping h_v76 h_v84 hinv82 s82 v76 v84
  store_step with Store.apply_rep s83 v75 v85 _ _ hinv83 h64 h_v75 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v75 h_v85 hinv83 s83 v75 v85
  store_step with Store.apply_rep s84 v72 v86 _ _ hinv84 h64 h_v72 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v72 h_v86 hinv84 s84 v72 v86
  store_step with CtorSpec.eo_and.constant s85 hinv85 h64 as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping hinv85 s85
  store_step with CtorSpec.eo__3c_3d.constant s86 hinv86 h64 as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping hinv86 s86
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s87 hinv87 h64 as ⟨v90, s88, hinv88, h_v90⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping hinv87 s87
  store_step with CtorSpec.eo_str_2esubstr.constant s88 hinv88 h64 as ⟨v91, s89, hinv89, h_v91⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping hinv88 s88
  store_step with Store.apply_rep s89 v91 v2 _ _ hinv89 h64 h_v91 h_v2 (by ns_tac) (by ns_tac) as ⟨v92, s90, hinv90, h_v92⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v91 hinv89 s89 v91
  step as ⟨e_v93, he_v93⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s90 _ _ rfl hinv90 h64 as ⟨v93, s91, hinv91, h_v93⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping hinv90 s90
  replace h_v93 := Represents.rep_of_eq h_v93 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v93]; decide)
  store_step with CtorSpec.eo_Int.constant s91 hinv91 h64 as ⟨v94, s92, hinv92, h_v94⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 h_v93 dropping he_v93 hinv91 e_v93 s91
  step as ⟨e_v95, he_v95⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s92 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv92 h64 as ⟨v95, s93, hinv93, h_v95⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping h_v93 h_v94 he_v95 hinv92 e_v95 s92 v93 v94
  store_step with Store.apply_rep s93 v92 v95 _ _ hinv93 h64 h_v92 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s94, hinv94, h_v96⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v92 h_v95 hinv93 s93 v92 v95
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s94 1#u32 (1) (by rfl) hinv94 h64 as ⟨v97, s95, hinv95, h_v97⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v96 dropping hinv94 s94
  store_step with Store.apply_rep s95 v96 v97 _ _ hinv95 h64 h_v96 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s96, hinv96, h_v98⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v96 h_v97 hinv95 s95 v96 v97
  store_step with Store.apply_rep s96 v90 v98 _ _ hinv96 h64 h_v90 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s97, hinv97, h_v99⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping h_v90 h_v98 hinv96 s96 v90 v98
  store_step with Store.apply_rep s97 v89 v99 _ _ hinv97 h64 h_v89 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s98, hinv98, h_v100⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v89 h_v99 hinv97 s97 v89 v99
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s98 90#u32 (90) (by rfl) hinv98 h64 as ⟨v101, s99, hinv99, h_v101⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v100 dropping hinv98 s98
  store_step with Store.apply_rep s99 v100 v101 _ _ hinv99 h64 h_v100 h_v101 (by ns_tac) (by ns_tac) as ⟨v102, s100, hinv100, h_v102⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v100 h_v101 hinv99 s99 v100 v101
  store_step with Store.apply_rep s100 v88 v102 _ _ hinv100 h64 h_v88 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s101, hinv101, h_v103⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v102 h_v88 hinv100 s100 v102 v88
  store_step with Store.literal_boolean_spec s101 true hinv101 h64 as ⟨v104, s102, hinv102, h_v104⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v103 dropping hinv101 s101
  store_step with Store.apply_rep s102 v103 v104 _ _ hinv102 h64 h_v103 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s103, hinv103, h_v105⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v103 h_v104 hinv102 s102 v103 v104
  store_step with Store.apply_rep s103 v87 v105 _ _ hinv103 h64 h_v87 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s104, hinv104, h_v106⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v105 h_v87 hinv103 s103 v105 v87
  store_step with Store.apply_rep s104 v71 v106 _ _ hinv104 h64 h_v71 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s105, hinv105, h_v107⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v106 h_v71 hinv104 s104 v106 v71
  store_step with CtorSpec.eo__2b.constant s105 hinv105 h64 as ⟨v108, s106, hinv106, h_v108⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping hinv105 s105
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s106 hinv106 h64 as ⟨v109, s107, hinv107, h_v109⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping hinv106 s106
  store_step with CtorSpec.eo_str_2esubstr.constant s107 hinv107 h64 as ⟨v110, s108, hinv108, h_v110⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping hinv107 s107
  store_step with Store.apply_rep s108 v110 v2 _ _ hinv108 h64 h_v110 h_v2 (by ns_tac) (by ns_tac) as ⟨v111, s109, hinv109, h_v111⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v110 hinv108 s108 v110
  step as ⟨e_v112, he_v112⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s109 _ _ rfl hinv109 h64 as ⟨v112, s110, hinv110, h_v112⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping hinv109 s109
  replace h_v112 := Represents.rep_of_eq h_v112 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v112]; decide)
  store_step with CtorSpec.eo_Int.constant s110 hinv110 h64 as ⟨v113, s111, hinv111, h_v113⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 h_v112 dropping he_v112 hinv110 e_v112 s110
  step as ⟨e_v114, he_v114⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s111 e_v114 (by rw [he_v114]; rfl) h_v112 h_v113 hinv111 h64 as ⟨v114, s112, hinv112, h_v114⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping h_v112 h_v113 he_v114 hinv111 e_v114 s111 v112 v113
  store_step with Store.apply_rep s112 v111 v114 _ _ hinv112 h64 h_v111 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s113, hinv113, h_v115⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v111 h_v114 hinv112 s112 v111 v114
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by rfl) hinv113 h64 as ⟨v116, s114, hinv114, h_v116⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v115 dropping hinv113 s113
  store_step with Store.apply_rep s114 v115 v116 _ _ hinv114 h64 h_v115 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s115, hinv115, h_v117⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v115 h_v116 hinv114 s114 v115 v116
  store_step with Store.apply_rep s115 v109 v117 _ _ hinv115 h64 h_v109 h_v117 (by ns_tac) (by ns_tac) as ⟨v118, s116, hinv116, h_v118⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping h_v109 h_v117 hinv115 s115 v109 v117
  store_step with Store.apply_rep s116 v108 v118 _ _ hinv116 h64 h_v108 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s117, hinv117, h_v119⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v108 h_v118 hinv116 s116 v108 v118
  store_step with CtorSpec.eo__2b.constant s117 hinv117 h64 as ⟨v120, s118, hinv118, h_v120⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping hinv117 s117
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s118 32#u32 (32) (by rfl) hinv118 h64 as ⟨v121, s119, hinv119, h_v121⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v120 dropping hinv118 s118
  store_step with Store.apply_rep s119 v120 v121 _ _ hinv119 h64 h_v120 h_v121 (by ns_tac) (by ns_tac) as ⟨v122, s120, hinv120, h_v122⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v120 h_v121 hinv119 s119 v120 v121
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by rfl) hinv120 h64 as ⟨v123, s121, hinv121, h_v123⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v122 dropping hinv120 s120
  store_step with Store.apply_rep s121 v122 v123 _ _ hinv121 h64 h_v122 h_v123 (by ns_tac) (by ns_tac) as ⟨v124, s122, hinv122, h_v124⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v122 h_v123 hinv121 s121 v122 v123
  store_step with Store.apply_rep s122 v119 v124 _ _ hinv122 h64 h_v119 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s123, hinv123, h_v125⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v119 h_v124 hinv122 s122 v119 v124
  store_step with Store.apply_rep s123 v107 v125 _ _ hinv123 h64 h_v107 h_v125 (by ns_tac) (by ns_tac) as ⟨v126, s124, hinv124, h_v126⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v107 h_v125 hinv123 s123 v107 v125
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s124 hinv124 h64 as ⟨v127, s125, hinv125, h_v127⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping hinv124 s124
  store_step with CtorSpec.eo_str_2esubstr.constant s125 hinv125 h64 as ⟨v128, s126, hinv126, h_v128⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping hinv125 s125
  store_step with Store.apply_rep s126 v128 v2 _ _ hinv126 h64 h_v128 h_v2 (by ns_tac) (by ns_tac) as ⟨v129, s127, hinv127, h_v129⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v128 h_v2 hinv126 s126 v128 v2
  step as ⟨e_v130, he_v130⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s127 _ _ rfl hinv127 h64 as ⟨v130, s128, hinv128, h_v130⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping hinv127 s127
  replace h_v130 := Represents.rep_of_eq h_v130 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v130]; decide)
  store_step with CtorSpec.eo_Int.constant s128 hinv128 h64 as ⟨v131, s129, hinv129, h_v131⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 h_v130 dropping he_v130 hinv128 e_v130 s128
  step as ⟨e_v132, he_v132⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s129 e_v132 (by rw [he_v132]; rfl) h_v130 h_v131 hinv129 h64 as ⟨v132, s130, hinv130, h_v132⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping h_v130 h_v131 he_v132 hinv129 e_v132 s129 v130 v131
  store_step with Store.apply_rep s130 v129 v132 _ _ hinv130 h64 h_v129 h_v132 (by ns_tac) (by ns_tac) as ⟨v133, s131, hinv131, h_v133⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v129 h_v132 hinv130 s130 v129 v132
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s131 1#u32 (1) (by rfl) hinv131 h64 as ⟨v134, s132, hinv132, h_v134⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v133 dropping hinv131 s131
  store_step with Store.apply_rep s132 v133 v134 _ _ hinv132 h64 h_v133 h_v134 (by ns_tac) (by ns_tac) as ⟨v135, s133, hinv133, h_v135⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v133 h_v134 hinv132 s132 v133 v134
  store_step with Store.apply_rep s133 v127 v135 _ _ hinv133 h64 h_v127 h_v135 (by ns_tac) (by ns_tac) as ⟨v136, s134, hinv134, h_v136⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping h_v127 h_v135 hinv133 s133 v127 v135
  store_step with Store.apply_rep s134 v126 v136 _ _ hinv134 h64 h_v126 h_v136 (by ns_tac) (by ns_tac) as ⟨v137, s135, hinv135, h_v137⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v126 h_v136 hinv134 s134 v126 v136
  store_step with Store.apply_rep s135 v70 v137 _ _ hinv135 h64 h_v70 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s136, hinv136, h_v138⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v137 h_v70 hinv135 s135 v137 v70
  store_step with Store.apply_rep s136 v54 v138 _ _ hinv136 h64 h_v54 h_v138 (by ns_tac) (by ns_tac) as ⟨v139, s137, hinv137, h_v139⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v138 h_v54 hinv136 s136 v138 v54
  store_step with Store.literal_boolean_spec s137 false hinv137 h64 as ⟨v140, s138, hinv138, h_v140⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v139 dropping hinv137 s137
  store_step with Store.apply_rep s138 v139 v140 _ _ hinv138 h64 h_v139 h_v140 (by ns_tac) (by ns_tac) as ⟨v141, s139, hinv139, h_v141⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v139 h_v140 hinv138 s138 v139 v140
  store_step with Store.apply_rep s139 v53 v141 _ _ hinv139 h64 h_v53 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s140, hinv140, h_v142⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 dropping h_v141 h_v53 hinv139 s139 v141 v53
  store_step with Store.apply_rep s140 v37 v142 _ _ hinv140 h64 h_v37 h_v142 (by ns_tac) (by ns_tac) as ⟨v143, s141, hinv141, h_v143⟩ growing hG carrying h_v16 h_v17 h_v26 dropping h_v142 h_v37 hinv140 s140 v142 v37
  store_step with Store.apply_rep s141 v26 v143 _ _ hinv141 h64 h_v26 h_v143 (by ns_tac) (by ns_tac) as ⟨v144, s142, hinv142, h_v144⟩ growing hG carrying h_v16 h_v17 dropping h_v143 h_v26 hinv141 s141 v143 v26
  store_step with Store.apply_rep s142 v17 v144 _ _ hinv142 h64 h_v17 h_v144 (by ns_tac) (by ns_tac) as ⟨v145, s143, hinv143, h_v145⟩ growing hG carrying h_v16 dropping h_v144 h_v17 hinv142 s142 v144 v17
  store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v146, s144, hinv144, h_v146⟩ growing hG carrying h_v16 h_v145 dropping hinv143 s143
  store_step with Store.apply_rep s144 v145 v146 _ _ hinv144 h64 h_v145 h_v146 (by ns_tac) (by ns_tac) as ⟨v147, s145, hinv145, h_v147⟩ growing hG carrying h_v16 dropping h_v145 h_v146 hinv144 s144 v145 v146
  store_step with Store.apply_rep s145 v16 v147 _ _ hinv145 h64 h_v16 h_v147 (by ns_tac) (by ns_tac) as ⟨v148, s146, hinv146, h_v148⟩ growing hG carrying dropping h_v147 h_v16 hinv145 s145 v147 v16
  case_done hinv146 hG with h_v148 in EoCases.__str_reduction_pred.case_13 using hn_a0 hn_v1 hn_v2

/-- Case 13 of `$str_reduction_pred`, called behind the test of its first pattern. -/
theorem try_13_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_13_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_13_eo__24str_5freduction_5fpred
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5flower as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_lower) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_reduction_pred.case_13
  · simp only [ite_true]
    exact case_13_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 4380000 in
theorem case_14_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_14_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_14
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_14
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with CtorSpec.eo__40purify.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v10 v12 _ _ hinv10 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping h_v10 h_v12 hinv10 s10 v10 v12
  store_step with Store.apply_rep s11 v9 v13 _ _ hinv11 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v4 h_v8 dropping h_v13 h_v9 hinv11 s11 v13 v9
  store_step with Store.apply_rep s12 v8 v14 _ _ hinv12 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 h_v8 hinv12 s12 v14 v8
  store_step with Store.apply_rep s13 v4 v15 _ _ hinv13 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v2 dropping h_v15 h_v4 hinv13 s13 v15 v4
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv14 s14
  store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv16 s16
  step as ⟨e_v20, he_v20⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping hinv17 s17
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v20]; decide)
  store_step with CtorSpec.eo_Int.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 h_v20 dropping he_v20 hinv18 e_v20 s18
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  store_step with Store.apply_rep s20 v19 v22 _ _ hinv20 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v19 h_v22 hinv20 s20 v19 v22
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v23 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 v24 _ _ hinv22 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v23 h_v24 hinv22 s22 v23 v24
  store_step with Store.apply_rep s23 v18 v25 _ _ hinv23 h64 h_v18 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v25 hinv23 s23 v18 v25
  store_step with CtorSpec.eo_or.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_not.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo__3e_3d.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping hinv26 s26
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s27 _ _ rfl hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 h_v30 dropping he_v30 hinv28 e_v30 s28
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s29 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping h_v30 h_v31 he_v32 hinv29 e_v32 s29 v30 v31
  store_step with Store.apply_rep s30 v29 v32 _ _ hinv30 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v29 h_v32 hinv30 s30 v29 v32
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v28 v35 _ _ hinv33 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping h_v28 h_v35 hinv33 s33 v28 v35
  store_step with Store.apply_rep s34 v27 v36 _ _ hinv34 h64 h_v27 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping h_v27 h_v36 hinv34 s34 v27 v36
  store_step with CtorSpec.eo_or.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_not.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping hinv36 s36
  store_step with CtorSpec.eo__3c.constant s37 hinv37 h64 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping hinv37 s37
  step as ⟨e_v41, he_v41⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s38 _ _ rfl hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping hinv38 s38
  replace h_v41 := Represents.rep_of_eq h_v41 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v41]; decide)
  store_step with CtorSpec.eo_Int.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 h_v41 dropping he_v41 hinv39 e_v41 s39
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s40 e_v43 (by rw [he_v43]; rfl) h_v41 h_v42 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v42 he_v43 hinv40 e_v43 s40 v41 v42
  store_step with Store.apply_rep s41 v40 v43 _ _ hinv41 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v40 h_v43 hinv41 s41 v40 v43
  store_step with CtorSpec.eo_str_2elen.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping hinv42 s42
  store_step with CtorSpec.eo__40purify.constant s43 hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping hinv43 s43
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping hinv44 s44
  store_step with Store.apply_rep s45 v47 v2 _ _ hinv45 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping h_v47 hinv45 s45 v47
  store_step with Store.apply_rep s46 v46 v48 _ _ hinv46 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping h_v46 h_v48 hinv46 s46 v46 v48
  store_step with Store.apply_rep s47 v45 v49 _ _ hinv47 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping h_v45 h_v49 hinv47 s47 v45 v49
  store_step with Store.apply_rep s48 v44 v50 _ _ hinv48 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v44 h_v50 hinv48 s48 v44 v50
  store_step with Store.apply_rep s49 v39 v51 _ _ hinv49 h64 h_v39 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping h_v39 h_v51 hinv49 s49 v39 v51
  store_step with Store.apply_rep s50 v38 v52 _ _ hinv50 h64 h_v38 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping h_v38 h_v52 hinv50 s50 v38 v52
  store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 dropping hinv51 s51
  store_step with CtorSpec.eo__3d.constant s52 hinv52 h64 as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo_str_2esubstr.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo__40purify.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s56 hinv56 h64 as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping hinv56 s56
  store_step with Store.apply_rep s57 v59 v2 _ _ hinv57 h64 h_v59 h_v2 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping h_v59 hinv57 s57 v59
  store_step with Store.apply_rep s58 v58 v60 _ _ hinv58 h64 h_v58 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_v58 h_v60 hinv58 s58 v58 v60
  store_step with Store.apply_rep s59 v57 v61 _ _ hinv59 h64 h_v57 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v61 hinv59 s59 v57 v61
  step as ⟨e_v63, he_v63⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s60 _ _ rfl hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping hinv60 s60
  replace h_v63 := Represents.rep_of_eq h_v63 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v63]; decide)
  store_step with CtorSpec.eo_Int.constant s61 hinv61 h64 as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 h_v63 dropping he_v63 hinv61 e_v63 s61
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s62 e_v65 (by rw [he_v65]; rfl) h_v63 h_v64 hinv62 h64 as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping h_v63 h_v64 he_v65 hinv62 e_v65 s62 v63 v64
  store_step with Store.apply_rep s63 v62 v65 _ _ hinv63 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v62 h_v65 hinv63 s63 v62 v65
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 1#u32 (1) (by rfl) hinv64 h64 as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v66 dropping hinv64 s64
  store_step with Store.apply_rep s65 v66 v67 _ _ hinv65 h64 h_v66 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v66 h_v67 hinv65 s65 v66 v67
  store_step with Store.apply_rep s66 v56 v68 _ _ hinv66 h64 h_v56 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v68 hinv66 s66 v56 v68
  store_step with Store.apply_rep s67 v55 v69 _ _ hinv67 h64 h_v55 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v55 h_v69 hinv67 s67 v55 v69
  store_step with CtorSpec.eo_ite.constant s68 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping hinv68 s68
  store_step with CtorSpec.eo_and.constant s69 hinv69 h64 as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping hinv69 s69
  store_step with CtorSpec.eo__3c_3d.constant s70 hinv70 h64 as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping hinv70 s70
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s71 97#u32 (97) (by rfl) hinv71 h64 as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v73 dropping hinv71 s71
  store_step with Store.apply_rep s72 v73 v74 _ _ hinv72 h64 h_v73 h_v74 (by ns_tac) (by ns_tac) as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v73 h_v74 hinv72 s72 v73 v74
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s73 hinv73 h64 as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping hinv73 s73
  store_step with CtorSpec.eo_str_2esubstr.constant s74 hinv74 h64 as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping hinv74 s74
  store_step with Store.apply_rep s75 v77 v2 _ _ hinv75 h64 h_v77 h_v2 (by ns_tac) (by ns_tac) as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v77 hinv75 s75 v77
  step as ⟨e_v79, he_v79⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping hinv76 s76
  replace h_v79 := Represents.rep_of_eq h_v79 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v79]; decide)
  store_step with CtorSpec.eo_Int.constant s77 hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 h_v79 dropping he_v79 hinv77 e_v79 s77
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s78 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv78 h64 as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping h_v79 h_v80 he_v81 hinv78 e_v81 s78 v79 v80
  store_step with Store.apply_rep s79 v78 v81 _ _ hinv79 h64 h_v78 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v78 h_v81 hinv79 s79 v78 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 1#u32 (1) (by rfl) hinv80 h64 as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v82 dropping hinv80 s80
  store_step with Store.apply_rep s81 v82 v83 _ _ hinv81 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v82 h_v83 hinv81 s81 v82 v83
  store_step with Store.apply_rep s82 v76 v84 _ _ hinv82 h64 h_v76 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping h_v76 h_v84 hinv82 s82 v76 v84
  store_step with Store.apply_rep s83 v75 v85 _ _ hinv83 h64 h_v75 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v75 h_v85 hinv83 s83 v75 v85
  store_step with Store.apply_rep s84 v72 v86 _ _ hinv84 h64 h_v72 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v72 h_v86 hinv84 s84 v72 v86
  store_step with CtorSpec.eo_and.constant s85 hinv85 h64 as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping hinv85 s85
  store_step with CtorSpec.eo__3c_3d.constant s86 hinv86 h64 as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping hinv86 s86
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s87 hinv87 h64 as ⟨v90, s88, hinv88, h_v90⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping hinv87 s87
  store_step with CtorSpec.eo_str_2esubstr.constant s88 hinv88 h64 as ⟨v91, s89, hinv89, h_v91⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping hinv88 s88
  store_step with Store.apply_rep s89 v91 v2 _ _ hinv89 h64 h_v91 h_v2 (by ns_tac) (by ns_tac) as ⟨v92, s90, hinv90, h_v92⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v91 hinv89 s89 v91
  step as ⟨e_v93, he_v93⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s90 _ _ rfl hinv90 h64 as ⟨v93, s91, hinv91, h_v93⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping hinv90 s90
  replace h_v93 := Represents.rep_of_eq h_v93 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v93]; decide)
  store_step with CtorSpec.eo_Int.constant s91 hinv91 h64 as ⟨v94, s92, hinv92, h_v94⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 h_v93 dropping he_v93 hinv91 e_v93 s91
  step as ⟨e_v95, he_v95⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s92 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv92 h64 as ⟨v95, s93, hinv93, h_v95⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping h_v93 h_v94 he_v95 hinv92 e_v95 s92 v93 v94
  store_step with Store.apply_rep s93 v92 v95 _ _ hinv93 h64 h_v92 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s94, hinv94, h_v96⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v92 h_v95 hinv93 s93 v92 v95
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s94 1#u32 (1) (by rfl) hinv94 h64 as ⟨v97, s95, hinv95, h_v97⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v96 dropping hinv94 s94
  store_step with Store.apply_rep s95 v96 v97 _ _ hinv95 h64 h_v96 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s96, hinv96, h_v98⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v96 h_v97 hinv95 s95 v96 v97
  store_step with Store.apply_rep s96 v90 v98 _ _ hinv96 h64 h_v90 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s97, hinv97, h_v99⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping h_v90 h_v98 hinv96 s96 v90 v98
  store_step with Store.apply_rep s97 v89 v99 _ _ hinv97 h64 h_v89 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s98, hinv98, h_v100⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v89 h_v99 hinv97 s97 v89 v99
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s98 122#u32 (122) (by rfl) hinv98 h64 as ⟨v101, s99, hinv99, h_v101⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v100 dropping hinv98 s98
  store_step with Store.apply_rep s99 v100 v101 _ _ hinv99 h64 h_v100 h_v101 (by ns_tac) (by ns_tac) as ⟨v102, s100, hinv100, h_v102⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v100 h_v101 hinv99 s99 v100 v101
  store_step with Store.apply_rep s100 v88 v102 _ _ hinv100 h64 h_v88 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s101, hinv101, h_v103⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v102 h_v88 hinv100 s100 v102 v88
  store_step with Store.literal_boolean_spec s101 true hinv101 h64 as ⟨v104, s102, hinv102, h_v104⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v103 dropping hinv101 s101
  store_step with Store.apply_rep s102 v103 v104 _ _ hinv102 h64 h_v103 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s103, hinv103, h_v105⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v103 h_v104 hinv102 s102 v103 v104
  store_step with Store.apply_rep s103 v87 v105 _ _ hinv103 h64 h_v87 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s104, hinv104, h_v106⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v105 h_v87 hinv103 s103 v105 v87
  store_step with Store.apply_rep s104 v71 v106 _ _ hinv104 h64 h_v71 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s105, hinv105, h_v107⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v106 h_v71 hinv104 s104 v106 v71
  store_step with CtorSpec.eo__2b.constant s105 hinv105 h64 as ⟨v108, s106, hinv106, h_v108⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping hinv105 s105
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s106 hinv106 h64 as ⟨v109, s107, hinv107, h_v109⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping hinv106 s106
  store_step with CtorSpec.eo_str_2esubstr.constant s107 hinv107 h64 as ⟨v110, s108, hinv108, h_v110⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping hinv107 s107
  store_step with Store.apply_rep s108 v110 v2 _ _ hinv108 h64 h_v110 h_v2 (by ns_tac) (by ns_tac) as ⟨v111, s109, hinv109, h_v111⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v110 hinv108 s108 v110
  step as ⟨e_v112, he_v112⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s109 _ _ rfl hinv109 h64 as ⟨v112, s110, hinv110, h_v112⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping hinv109 s109
  replace h_v112 := Represents.rep_of_eq h_v112 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v112]; decide)
  store_step with CtorSpec.eo_Int.constant s110 hinv110 h64 as ⟨v113, s111, hinv111, h_v113⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 h_v112 dropping he_v112 hinv110 e_v112 s110
  step as ⟨e_v114, he_v114⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s111 e_v114 (by rw [he_v114]; rfl) h_v112 h_v113 hinv111 h64 as ⟨v114, s112, hinv112, h_v114⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping h_v112 h_v113 he_v114 hinv111 e_v114 s111 v112 v113
  store_step with Store.apply_rep s112 v111 v114 _ _ hinv112 h64 h_v111 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s113, hinv113, h_v115⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v111 h_v114 hinv112 s112 v111 v114
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by rfl) hinv113 h64 as ⟨v116, s114, hinv114, h_v116⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v115 dropping hinv113 s113
  store_step with Store.apply_rep s114 v115 v116 _ _ hinv114 h64 h_v115 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s115, hinv115, h_v117⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v115 h_v116 hinv114 s114 v115 v116
  store_step with Store.apply_rep s115 v109 v117 _ _ hinv115 h64 h_v109 h_v117 (by ns_tac) (by ns_tac) as ⟨v118, s116, hinv116, h_v118⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping h_v109 h_v117 hinv115 s115 v109 v117
  store_step with Store.apply_rep s116 v108 v118 _ _ hinv116 h64 h_v108 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s117, hinv117, h_v119⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v108 h_v118 hinv116 s116 v108 v118
  store_step with CtorSpec.eo__2b.constant s117 hinv117 h64 as ⟨v120, s118, hinv118, h_v120⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping hinv117 s117
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s118 32#u32 (-32) (by rfl) hinv118 h64 as ⟨v121, s119, hinv119, h_v121⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v120 dropping hinv118 s118
  store_step with Store.apply_rep s119 v120 v121 _ _ hinv119 h64 h_v120 h_v121 (by ns_tac) (by ns_tac) as ⟨v122, s120, hinv120, h_v122⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v120 h_v121 hinv119 s119 v120 v121
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by rfl) hinv120 h64 as ⟨v123, s121, hinv121, h_v123⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v122 dropping hinv120 s120
  store_step with Store.apply_rep s121 v122 v123 _ _ hinv121 h64 h_v122 h_v123 (by ns_tac) (by ns_tac) as ⟨v124, s122, hinv122, h_v124⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v122 h_v123 hinv121 s121 v122 v123
  store_step with Store.apply_rep s122 v119 v124 _ _ hinv122 h64 h_v119 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s123, hinv123, h_v125⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v119 h_v124 hinv122 s122 v119 v124
  store_step with Store.apply_rep s123 v107 v125 _ _ hinv123 h64 h_v107 h_v125 (by ns_tac) (by ns_tac) as ⟨v126, s124, hinv124, h_v126⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v107 h_v125 hinv123 s123 v107 v125
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s124 hinv124 h64 as ⟨v127, s125, hinv125, h_v127⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping hinv124 s124
  store_step with CtorSpec.eo_str_2esubstr.constant s125 hinv125 h64 as ⟨v128, s126, hinv126, h_v128⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping hinv125 s125
  store_step with Store.apply_rep s126 v128 v2 _ _ hinv126 h64 h_v128 h_v2 (by ns_tac) (by ns_tac) as ⟨v129, s127, hinv127, h_v129⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v128 h_v2 hinv126 s126 v128 v2
  step as ⟨e_v130, he_v130⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s127 _ _ rfl hinv127 h64 as ⟨v130, s128, hinv128, h_v130⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping hinv127 s127
  replace h_v130 := Represents.rep_of_eq h_v130 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v130]; decide)
  store_step with CtorSpec.eo_Int.constant s128 hinv128 h64 as ⟨v131, s129, hinv129, h_v131⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 h_v130 dropping he_v130 hinv128 e_v130 s128
  step as ⟨e_v132, he_v132⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s129 e_v132 (by rw [he_v132]; rfl) h_v130 h_v131 hinv129 h64 as ⟨v132, s130, hinv130, h_v132⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping h_v130 h_v131 he_v132 hinv129 e_v132 s129 v130 v131
  store_step with Store.apply_rep s130 v129 v132 _ _ hinv130 h64 h_v129 h_v132 (by ns_tac) (by ns_tac) as ⟨v133, s131, hinv131, h_v133⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v129 h_v132 hinv130 s130 v129 v132
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s131 1#u32 (1) (by rfl) hinv131 h64 as ⟨v134, s132, hinv132, h_v134⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v133 dropping hinv131 s131
  store_step with Store.apply_rep s132 v133 v134 _ _ hinv132 h64 h_v133 h_v134 (by ns_tac) (by ns_tac) as ⟨v135, s133, hinv133, h_v135⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v133 h_v134 hinv132 s132 v133 v134
  store_step with Store.apply_rep s133 v127 v135 _ _ hinv133 h64 h_v127 h_v135 (by ns_tac) (by ns_tac) as ⟨v136, s134, hinv134, h_v136⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping h_v127 h_v135 hinv133 s133 v127 v135
  store_step with Store.apply_rep s134 v126 v136 _ _ hinv134 h64 h_v126 h_v136 (by ns_tac) (by ns_tac) as ⟨v137, s135, hinv135, h_v137⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v126 h_v136 hinv134 s134 v126 v136
  store_step with Store.apply_rep s135 v70 v137 _ _ hinv135 h64 h_v70 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s136, hinv136, h_v138⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v137 h_v70 hinv135 s135 v137 v70
  store_step with Store.apply_rep s136 v54 v138 _ _ hinv136 h64 h_v54 h_v138 (by ns_tac) (by ns_tac) as ⟨v139, s137, hinv137, h_v139⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v138 h_v54 hinv136 s136 v138 v54
  store_step with Store.literal_boolean_spec s137 false hinv137 h64 as ⟨v140, s138, hinv138, h_v140⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v139 dropping hinv137 s137
  store_step with Store.apply_rep s138 v139 v140 _ _ hinv138 h64 h_v139 h_v140 (by ns_tac) (by ns_tac) as ⟨v141, s139, hinv139, h_v141⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v139 h_v140 hinv138 s138 v139 v140
  store_step with Store.apply_rep s139 v53 v141 _ _ hinv139 h64 h_v53 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s140, hinv140, h_v142⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 dropping h_v141 h_v53 hinv139 s139 v141 v53
  store_step with Store.apply_rep s140 v37 v142 _ _ hinv140 h64 h_v37 h_v142 (by ns_tac) (by ns_tac) as ⟨v143, s141, hinv141, h_v143⟩ growing hG carrying h_v16 h_v17 h_v26 dropping h_v142 h_v37 hinv140 s140 v142 v37
  store_step with Store.apply_rep s141 v26 v143 _ _ hinv141 h64 h_v26 h_v143 (by ns_tac) (by ns_tac) as ⟨v144, s142, hinv142, h_v144⟩ growing hG carrying h_v16 h_v17 dropping h_v143 h_v26 hinv141 s141 v143 v26
  store_step with Store.apply_rep s142 v17 v144 _ _ hinv142 h64 h_v17 h_v144 (by ns_tac) (by ns_tac) as ⟨v145, s143, hinv143, h_v145⟩ growing hG carrying h_v16 dropping h_v144 h_v17 hinv142 s142 v144 v17
  store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v146, s144, hinv144, h_v146⟩ growing hG carrying h_v16 h_v145 dropping hinv143 s143
  store_step with Store.apply_rep s144 v145 v146 _ _ hinv144 h64 h_v145 h_v146 (by ns_tac) (by ns_tac) as ⟨v147, s145, hinv145, h_v147⟩ growing hG carrying h_v16 dropping h_v145 h_v146 hinv144 s144 v145 v146
  store_step with Store.apply_rep s145 v16 v147 _ _ hinv145 h64 h_v16 h_v147 (by ns_tac) (by ns_tac) as ⟨v148, s146, hinv146, h_v148⟩ growing hG carrying dropping h_v147 h_v16 hinv145 s145 v147 v16
  case_done hinv146 hG with h_v148 in EoCases.__str_reduction_pred.case_14 using hn_a0 hn_v1 hn_v2

/-- Case 14 of `$str_reduction_pred`, called behind the test of its first pattern. -/
theorem try_14_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_14_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_14_eo__24str_5freduction_5fpred
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fupper as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_upper) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_reduction_pred.case_14
  · simp only [ite_true]
    exact case_14_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 2940000 in
theorem case_15_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_15_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_15
  store_step with CtorSpec.eo_str_2erev.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_15
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with CtorSpec.eo__40purify.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2erev.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v10 v12 _ _ hinv10 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping h_v10 h_v12 hinv10 s10 v10 v12
  store_step with Store.apply_rep s11 v9 v13 _ _ hinv11 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v4 h_v8 dropping h_v13 h_v9 hinv11 s11 v13 v9
  store_step with Store.apply_rep s12 v8 v14 _ _ hinv12 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 h_v8 hinv12 s12 v14 v8
  store_step with Store.apply_rep s13 v4 v15 _ _ hinv13 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v2 dropping h_v15 h_v4 hinv13 s13 v15 v4
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv14 s14
  store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv16 s16
  step as ⟨e_v20, he_v20⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping hinv17 s17
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v20]; decide)
  store_step with CtorSpec.eo_Int.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 h_v20 dropping he_v20 hinv18 e_v20 s18
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  store_step with Store.apply_rep s20 v19 v22 _ _ hinv20 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v19 h_v22 hinv20 s20 v19 v22
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v23 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 v24 _ _ hinv22 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v23 h_v24 hinv22 s22 v23 v24
  store_step with Store.apply_rep s23 v18 v25 _ _ hinv23 h64 h_v18 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v25 hinv23 s23 v18 v25
  store_step with CtorSpec.eo_or.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_not.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo__3e_3d.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping hinv26 s26
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s27 _ _ rfl hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 h_v30 dropping he_v30 hinv28 e_v30 s28
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s29 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping h_v30 h_v31 he_v32 hinv29 e_v32 s29 v30 v31
  store_step with Store.apply_rep s30 v29 v32 _ _ hinv30 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v29 h_v32 hinv30 s30 v29 v32
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v28 v35 _ _ hinv33 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping h_v28 h_v35 hinv33 s33 v28 v35
  store_step with Store.apply_rep s34 v27 v36 _ _ hinv34 h64 h_v27 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping h_v27 h_v36 hinv34 s34 v27 v36
  store_step with CtorSpec.eo_or.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_not.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping hinv36 s36
  store_step with CtorSpec.eo__3c.constant s37 hinv37 h64 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping hinv37 s37
  step as ⟨e_v41, he_v41⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s38 _ _ rfl hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping hinv38 s38
  replace h_v41 := Represents.rep_of_eq h_v41 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v41]; decide)
  store_step with CtorSpec.eo_Int.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 h_v41 dropping he_v41 hinv39 e_v41 s39
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s40 e_v43 (by rw [he_v43]; rfl) h_v41 h_v42 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v42 he_v43 hinv40 e_v43 s40 v41 v42
  store_step with Store.apply_rep s41 v40 v43 _ _ hinv41 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v40 h_v43 hinv41 s41 v40 v43
  store_step with CtorSpec.eo_str_2elen.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping hinv42 s42
  store_step with CtorSpec.eo__40purify.constant s43 hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping hinv43 s43
  store_step with CtorSpec.eo_str_2erev.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping hinv44 s44
  store_step with Store.apply_rep s45 v47 v2 _ _ hinv45 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping h_v47 hinv45 s45 v47
  store_step with Store.apply_rep s46 v46 v48 _ _ hinv46 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping h_v46 h_v48 hinv46 s46 v46 v48
  store_step with Store.apply_rep s47 v45 v49 _ _ hinv47 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping h_v45 h_v49 hinv47 s47 v45 v49
  store_step with Store.apply_rep s48 v44 v50 _ _ hinv48 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v44 h_v50 hinv48 s48 v44 v50
  store_step with Store.apply_rep s49 v39 v51 _ _ hinv49 h64 h_v39 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping h_v39 h_v51 hinv49 s49 v39 v51
  store_step with Store.apply_rep s50 v38 v52 _ _ hinv50 h64 h_v38 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping h_v38 h_v52 hinv50 s50 v38 v52
  store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 dropping hinv51 s51
  store_step with CtorSpec.eo__3d.constant s52 hinv52 h64 as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2esubstr.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo__40purify.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo_str_2erev.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with Store.apply_rep s56 v58 v2 _ _ hinv56 h64 h_v58 h_v2 (by ns_tac) (by ns_tac) as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_v58 hinv56 s56 v58
  store_step with Store.apply_rep s57 v57 v59 _ _ hinv57 h64 h_v57 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v59 hinv57 s57 v57 v59
  store_step with Store.apply_rep s58 v56 v60 _ _ hinv58 h64 h_v56 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v60 hinv58 s58 v56 v60
  step as ⟨e_v62, he_v62⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s59 _ _ rfl hinv59 h64 as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v61 dropping hinv59 s59
  replace h_v62 := Represents.rep_of_eq h_v62 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v62]; decide)
  store_step with CtorSpec.eo_Int.constant s60 hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v61 h_v62 dropping he_v62 hinv60 e_v62 s60
  step as ⟨e_v64, he_v64⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s61 e_v64 (by rw [he_v64]; rfl) h_v62 h_v63 hinv61 h64 as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v61 dropping h_v62 h_v63 he_v64 hinv61 e_v64 s61 v62 v63
  store_step with Store.apply_rep s62 v61 v64 _ _ hinv62 h64 h_v61 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v61 h_v64 hinv62 s62 v61 v64
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s63 1#u32 (1) (by rfl) hinv63 h64 as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v65 dropping hinv63 s63
  store_step with Store.apply_rep s64 v65 v66 _ _ hinv64 h64 h_v65 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v65 h_v66 hinv64 s64 v65 v66
  store_step with Store.apply_rep s65 v55 v67 _ _ hinv65 h64 h_v55 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v55 h_v67 hinv65 s65 v55 v67
  store_step with CtorSpec.eo_str_2esubstr.constant s66 hinv66 h64 as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping hinv66 s66
  store_step with Store.apply_rep s67 v69 v2 _ _ hinv67 h64 h_v69 h_v2 (by ns_tac) (by ns_tac) as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping h_v69 hinv67 s67 v69
  store_step with CtorSpec.eo__2d.constant s68 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 dropping hinv68 s68
  store_step with CtorSpec.eo_str_2elen.constant s69 hinv69 h64 as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v71 dropping hinv69 s69
  store_step with Store.apply_rep s70 v72 v2 _ _ hinv70 h64 h_v72 h_v2 (by ns_tac) (by ns_tac) as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v71 dropping h_v2 h_v72 hinv70 s70 v2 v72
  store_step with Store.apply_rep s71 v71 v73 _ _ hinv71 h64 h_v71 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 dropping h_v71 h_v73 hinv71 s71 v71 v73
  store_step with CtorSpec.eo__2b.constant s72 hinv72 h64 as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 dropping hinv72 s72
  step as ⟨e_v76, he_v76⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s73 _ _ rfl hinv73 h64 as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v75 dropping hinv73 s73
  replace h_v76 := Represents.rep_of_eq h_v76 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v76]; decide)
  store_step with CtorSpec.eo_Int.constant s74 hinv74 h64 as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v75 h_v76 dropping he_v76 hinv74 e_v76 s74
  step as ⟨e_v78, he_v78⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s75 e_v78 (by rw [he_v78]; rfl) h_v76 h_v77 hinv75 h64 as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v75 dropping h_v76 h_v77 he_v78 hinv75 e_v78 s75 v76 v77
  store_step with Store.apply_rep s76 v75 v78 _ _ hinv76 h64 h_v75 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 dropping h_v75 h_v78 hinv76 s76 v75 v78
  store_step with CtorSpec.eo__2b.constant s77 hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 dropping hinv77 s77
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s78 1#u32 (1) (by rfl) hinv78 h64 as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 h_v80 dropping hinv78 s78
  store_step with Store.apply_rep s79 v80 v81 _ _ hinv79 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 dropping h_v80 h_v81 hinv79 s79 v80 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 0#u32 (0) (by rfl) hinv80 h64 as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 h_v82 dropping hinv80 s80
  store_step with Store.apply_rep s81 v82 v83 _ _ hinv81 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 dropping h_v82 h_v83 hinv81 s81 v82 v83
  store_step with Store.apply_rep s82 v79 v84 _ _ hinv82 h64 h_v79 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 dropping h_v79 h_v84 hinv82 s82 v79 v84
  store_step with Store.apply_rep s83 v74 v85 _ _ hinv83 h64 h_v74 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 dropping h_v74 h_v85 hinv83 s83 v74 v85
  store_step with Store.apply_rep s84 v70 v86 _ _ hinv84 h64 h_v70 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping h_v70 h_v86 hinv84 s84 v70 v86
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s85 1#u32 (1) (by rfl) hinv85 h64 as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v87 dropping hinv85 s85
  store_step with Store.apply_rep s86 v87 v88 _ _ hinv86 h64 h_v87 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping h_v87 h_v88 hinv86 s86 v87 v88
  store_step with Store.apply_rep s87 v68 v89 _ _ hinv87 h64 h_v68 h_v89 (by ns_tac) (by ns_tac) as ⟨v90, s88, hinv88, h_v90⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v68 h_v89 hinv87 s87 v68 v89
  store_step with Store.apply_rep s88 v54 v90 _ _ hinv88 h64 h_v54 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s89, hinv89, h_v91⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v54 h_v90 hinv88 s88 v54 v90
  store_step with Store.literal_boolean_spec s89 false hinv89 h64 as ⟨v92, s90, hinv90, h_v92⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v91 dropping hinv89 s89
  store_step with Store.apply_rep s90 v91 v92 _ _ hinv90 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s91, hinv91, h_v93⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v91 h_v92 hinv90 s90 v91 v92
  store_step with Store.apply_rep s91 v53 v93 _ _ hinv91 h64 h_v53 h_v93 (by ns_tac) (by ns_tac) as ⟨v94, s92, hinv92, h_v94⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 dropping h_v53 h_v93 hinv91 s91 v53 v93
  store_step with Store.apply_rep s92 v37 v94 _ _ hinv92 h64 h_v37 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s93, hinv93, h_v95⟩ growing hG carrying h_v16 h_v17 h_v26 dropping h_v37 h_v94 hinv92 s92 v37 v94
  store_step with Store.apply_rep s93 v26 v95 _ _ hinv93 h64 h_v26 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s94, hinv94, h_v96⟩ growing hG carrying h_v16 h_v17 dropping h_v26 h_v95 hinv93 s93 v26 v95
  store_step with Store.apply_rep s94 v17 v96 _ _ hinv94 h64 h_v17 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s95, hinv95, h_v97⟩ growing hG carrying h_v16 dropping h_v17 h_v96 hinv94 s94 v17 v96
  store_step with Store.literal_boolean_spec s95 true hinv95 h64 as ⟨v98, s96, hinv96, h_v98⟩ growing hG carrying h_v16 h_v97 dropping hinv95 s95
  store_step with Store.apply_rep s96 v97 v98 _ _ hinv96 h64 h_v97 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s97, hinv97, h_v99⟩ growing hG carrying h_v16 dropping h_v97 h_v98 hinv96 s96 v97 v98
  store_step with Store.apply_rep s97 v16 v99 _ _ hinv97 h64 h_v16 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s98, hinv98, h_v100⟩ growing hG carrying dropping h_v16 h_v99 hinv97 s97 v16 v99
  case_done hinv98 hG with h_v100 in EoCases.__str_reduction_pred.case_15 using hn_a0 hn_v1 hn_v2

/-- Case 15 of `$str_reduction_pred`, called behind the test of its first pattern. -/
theorem try_15_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_15_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_15_eo__24str_5freduction_5fpred
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2erev as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_rev) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_reduction_pred.case_15
  · simp only [ite_true]
    exact case_15_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem cases_0_0_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_0 x_a0 = none ∧ EoCases.__str_reduction_pred.case_1 x_a0 = none ∧ EoCases.__str_reduction_pred.case_2 x_a0 = none ∧ EoCases.__str_reduction_pred.case_3 x_a0 = none ∧ EoCases.__str_reduction_pred.case_4 x_a0 = none ∧ EoCases.__str_reduction_pred.case_5 x_a0 = none ∧ EoCases.__str_reduction_pred.case_6 x_a0 = none ∧ EoCases.__str_reduction_pred.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  group_step with try_0_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [] ++ [EoCases.__str_reduction_pred.case_0 x_a0] ++ [EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with try_1_eo__24str_5freduction_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0] ++ [EoCases.__str_reduction_pred.case_1 x_a0] ++ [EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with try_2_eo__24str_5freduction_5fpred_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0] ++ [EoCases.__str_reduction_pred.case_2 x_a0] ++ [EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with try_3_eo__24str_5freduction_5fpred_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0] ++ [EoCases.__str_reduction_pred.case_3 x_a0] ++ [EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_step with try_4_eo__24str_5freduction_5fpred_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0] ++ [EoCases.__str_reduction_pred.case_4 x_a0] ++ [EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  group_step with try_5_eo__24str_5freduction_5fpred_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0] ++ [EoCases.__str_reduction_pred.case_5 x_a0] ++ [EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with try_6_eo__24str_5freduction_5fpred_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0] ++ [EoCases.__str_reduction_pred.case_6 x_a0] ++ [EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with try_7_eo__24str_5freduction_5fpred_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0] ++ [EoCases.__str_reduction_pred.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_8 x_a0 = none ∧ EoCases.__str_reduction_pred.case_9 x_a0 = none ∧ EoCases.__str_reduction_pred.case_10 x_a0 = none ∧ EoCases.__str_reduction_pred.case_11 x_a0 = none ∧ EoCases.__str_reduction_pred.case_12 x_a0 = none ∧ EoCases.__str_reduction_pred.case_13 x_a0 = none ∧ EoCases.__str_reduction_pred.case_14 x_a0 = none ∧ EoCases.__str_reduction_pred.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  group_step with try_8_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [] ++ [EoCases.__str_reduction_pred.case_8 x_a0] ++ [EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with try_9_eo__24str_5freduction_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0] ++ [EoCases.__str_reduction_pred.case_9 x_a0] ++ [EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with try_10_eo__24str_5freduction_5fpred_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0] ++ [EoCases.__str_reduction_pred.case_10 x_a0] ++ [EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_step with try_11_eo__24str_5freduction_5fpred_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0] ++ [EoCases.__str_reduction_pred.case_11 x_a0] ++ [EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hl_8 hl_9 hl_10
  group_step with try_12_eo__24str_5freduction_5fpred_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0] ++ [EoCases.__str_reduction_pred.case_12 x_a0] ++ [EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11
  group_step with try_13_eo__24str_5freduction_5fpred_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0] ++ [EoCases.__str_reduction_pred.case_13 x_a0] ++ [EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_13⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with try_14_eo__24str_5freduction_5fpred_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0] ++ [EoCases.__str_reduction_pred.case_14 x_a0] ++ [EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_14⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with try_15_eo__24str_5freduction_5fpred_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0] ++ [EoCases.__str_reduction_pred.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

/-- logos's `__str_reduction_pred` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5freduction_5fpred.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_reduction_pred x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0, EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_reduction_pred
  unfold EoCases.__str_reduction_pred.case_0 EoCases.__str_reduction_pred.case_1 EoCases.__str_reduction_pred.case_2 EoCases.__str_reduction_pred.case_3 EoCases.__str_reduction_pred.case_4 EoCases.__str_reduction_pred.case_5 EoCases.__str_reduction_pred.case_6 EoCases.__str_reduction_pred.case_7 EoCases.__str_reduction_pred.case_8 EoCases.__str_reduction_pred.case_9 EoCases.__str_reduction_pred.case_10 EoCases.__str_reduction_pred.case_11 EoCases.__str_reduction_pred.case_12 EoCases.__str_reduction_pred.case_13 EoCases.__str_reduction_pred.case_14 EoCases.__str_reduction_pred.case_15
  logos_eq

theorem body_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_reduction_pred x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5freduction_5fpred.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_0_0_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0, EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [] ++ [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] ++ [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0
  body_group_step with cases_0_1_eo__24str_5freduction_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0, EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] ++ [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 in EoCases.__str_reduction_pred.case_0 EoCases.__str_reduction_pred.case_1 EoCases.__str_reduction_pred.case_2 EoCases.__str_reduction_pred.case_3 EoCases.__str_reduction_pred.case_4 EoCases.__str_reduction_pred.case_5 EoCases.__str_reduction_pred.case_6 EoCases.__str_reduction_pred.case_7 EoCases.__str_reduction_pred.case_8 EoCases.__str_reduction_pred.case_9 EoCases.__str_reduction_pred.case_10 EoCases.__str_reduction_pred.case_11 EoCases.__str_reduction_pred.case_12 EoCases.__str_reduction_pred.case_13 EoCases.__str_reduction_pred.case_14 EoCases.__str_reduction_pred.case_15

theorem eo__24str_5freduction_5fpred_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5freduction_5fpred.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5freduction_5fpred
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5freduction_5fpred s1 a0) (fun s' t => Represents.rep s' t (__str_reduction_pred x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5freduction_5fpred_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
