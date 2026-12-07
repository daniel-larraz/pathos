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

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v58 (n : Nat) (ih : Specs n) (s24 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv24 : s24.Inv) (h64 : Platform64) (hrem : s24.remaining ≤ n) (h_a0 : Represents.rep s24 a0 x_a0) (h_v4 : Represents.rep s24 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_1_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_1_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s24
  rcases Store.boolean_value_term h_a0 with ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩
  · ite_branch hbv_52
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v4 h_v52 dropping
    step as ⟨e_v54, he_v54⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v54 (by rw [he_v54]; rfl) h_v53 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v4 h_v52 dropping h_v53 he_v54 e_v54 v53
    step as ⟨e_v55, he_v55⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v55 (by rw [he_v55]; rfl) h_v52 h_v54 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v4 dropping h_v52 h_v54 he_v55 hinv27 e_v55 s27 v52 v54
    ite_done hinv28 hG with (eo_ite_true_rep _ hx_52 h_v55)
  · ite_branch hbv_52
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v56, s25, hinv25, h_v56⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v57, he_v57⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v57 (by rw [he_v57]; rfl) h_v56 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s26, hinv26, h_v57⟩ growing hG carrying dropping h_v4 h_v56 he_v57 hinv25 e_v57 s25 v56
    ite_done hinv26 hG with (eo_ite_false_rep _ hx_52 h_v57)
  · ite_branch hbv_52
    ite_stuck hinv24 hG with hx_52

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v71 (n : Nat) (ih : Specs n) (s31 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv31 : s31.Inv) (h64 : Platform64) (hrem : s31.remaining ≤ n) (h_a0 : Represents.rep s31 a0 x_a0) (h_v4 : Represents.rep s31 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_2_eo__24eo_5fprog_5fconcat_5fcprop s31 a0 v4 ⦃ r s' => s'.Inv ∧ s31.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_2_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s31
  rcases Store.boolean_value_term h_a0 with ⟨hx_65, hbv_65⟩ | ⟨hx_65, hbv_65⟩ | ⟨hx_65, hbv_65⟩
  · ite_branch hbv_65
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s31 hinv31 h64 as ⟨v65, s32, hinv32, h_v65⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v66, s33, hinv33, h_v66⟩ growing hG carrying h_v4 h_v65 dropping
    step as ⟨e_v67, he_v67⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s33 e_v67 (by rw [he_v67]; rfl) h_v66 h_v4 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v67, s34, hinv34, h_v67⟩ growing hG carrying h_v4 h_v65 dropping h_v66 he_v67 e_v67 v66
    step as ⟨e_v68, he_v68⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s34 e_v68 (by rw [he_v68]; rfl) h_v65 h_v67 hinv34 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v68, s35, hinv35, h_v68⟩ growing hG carrying h_v4 dropping h_v65 h_v67 he_v68 hinv34 e_v68 s34 v65 v67
    ite_done hinv35 hG with (eo_ite_true_rep _ hx_65 h_v68)
  · ite_branch hbv_65
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s31 hinv31 h64 as ⟨v69, s32, hinv32, h_v69⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v70, he_v70⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s32 e_v70 (by rw [he_v70]; rfl) h_v69 h_v4 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v70, s33, hinv33, h_v70⟩ growing hG carrying dropping h_v4 h_v69 he_v70 hinv32 e_v70 s32 v69
    ite_done hinv33 hG with (eo_ite_false_rep _ hx_65 h_v70)
  · ite_branch hbv_65
    ite_stuck hinv31 hG with hx_65

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v183 (n : Nat) (ih : Specs n) (s37 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv37 : s37.Inv) (h64 : Platform64) (hrem : s37.remaining ≤ n) (h_a0 : Represents.rep s37 a0 x_a0) (h_v4 : Represents.rep s37 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_15_eo__24eo_5fprog_5fconcat_5fcprop s37 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_15_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s37
  rcases Store.boolean_value_term h_a0 with ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩
  · ite_branch hbv_77
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v77, s38, hinv38, h_v77⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v78, s39, hinv39, h_v78⟩ growing hG carrying h_a0 h_v4 h_v77 dropping
    have h_ite_v127 := (show if_8_eo__24eo_5fprog_5fconcat_5fcprop s39 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s39.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_8_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s39
      rcases Store.boolean_value_term h_a0 with ⟨hx_79, hbv_79⟩ | ⟨hx_79, hbv_79⟩ | ⟨hx_79, hbv_79⟩
      · ite_branch hbv_79
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v79, s40, hinv40, h_v79⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping
        have h_ite_v86 := (show if_3_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v4 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_3_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s40
          rcases Store.boolean_value_term h_a0 with ⟨hx_80, hbv_80⟩ | ⟨hx_80, hbv_80⟩ | ⟨hx_80, hbv_80⟩
          · ite_branch hbv_80
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v80, s41, hinv41, h_v80⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v81, s42, hinv42, h_v81⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 h_v80 dropping
            step as ⟨e_v82, he_v82⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v82 (by rw [he_v82]; rfl) h_v81 h_v4 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v82, s43, hinv43, h_v82⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 h_v80 dropping h_v81 he_v82 e_v82 v81
            step as ⟨e_v83, he_v83⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v83 (by rw [he_v83]; rfl) h_v80 h_v82 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v83, s44, hinv44, h_v83⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 dropping h_v80 h_v82 he_v83 e_v83 v80 v82
            ite_done hinv44 hG with (eo_ite_true_rep _ hx_80 h_v83)
          · ite_branch hbv_80
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v84, s41, hinv41, h_v84⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 dropping
            step as ⟨e_v85, he_v85⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v85 (by rw [he_v85]; rfl) h_v84 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v85, s42, hinv42, h_v85⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 dropping h_v84 he_v85 e_v85 v84
            ite_done hinv42 hG with (eo_ite_false_rep _ hx_80 h_v85)
          · ite_branch hbv_80
            ite_stuck hinv40 hG with hx_80)
        store_step with h_ite_v86 as ⟨v86, s41, hinv41, h_v86⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 dropping h_ite_v86
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by scalar_tac) hinv41 h64 as ⟨v87, s42, hinv42, h_v87⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v79 h_v86 dropping
        step as ⟨e_v88, he_v88⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v88 (by rw [he_v88]; rfl) h_v79 h_v86 h_v87 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v88, s43, hinv43, h_v88⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping h_v79 h_v86 h_v87 he_v88 e_v88 v79 v86 v87
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s43 0#u32 (0) (by scalar_tac) hinv43 h64 as ⟨v89, s44, hinv44, h_v89⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v90, s45, hinv45, h_v90⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 dropping
        have h_ite_v97 := (show if_4_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v4 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_4_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s45
          rcases Store.boolean_value_term h_a0 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
          · ite_branch hbv_91
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v91, s46, hinv46, h_v91⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v92, s47, hinv47, h_v92⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 h_v91 dropping
            step as ⟨e_v93, he_v93⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v93 (by rw [he_v93]; rfl) h_v92 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v93, s48, hinv48, h_v93⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 h_v91 dropping h_v92 he_v93 e_v93 v92
            step as ⟨e_v94, he_v94⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v94 (by rw [he_v94]; rfl) h_v91 h_v93 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v94, s49, hinv49, h_v94⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 dropping h_v91 h_v93 he_v94 e_v94 v91 v93
            ite_done hinv49 hG with (eo_ite_true_rep _ hx_91 h_v94)
          · ite_branch hbv_91
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v95, s46, hinv46, h_v95⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 dropping
            step as ⟨e_v96, he_v96⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v96 (by rw [he_v96]; rfl) h_v95 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v96, s47, hinv47, h_v96⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 dropping h_v95 he_v96 e_v96 v95
            ite_done hinv47 hG with (eo_ite_false_rep _ hx_91 h_v96)
          · ite_branch hbv_91
            ite_stuck hinv45 hG with hx_91)
        store_step with h_ite_v97 as ⟨v97, s46, hinv46, h_v97⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 dropping h_ite_v97
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by scalar_tac) hinv46 h64 as ⟨v98, s47, hinv47, h_v98⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v90 h_v97 dropping
        step as ⟨e_v99, he_v99⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v99 (by rw [he_v99]; rfl) h_v90 h_v97 h_v98 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v99, s48, hinv48, h_v99⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 dropping h_v90 h_v97 h_v98 he_v99 e_v99 v90 v97 v98
        step as ⟨e_v100, he_v100⟩
        store_step with Store.builtin_spec_len s48 e_v100 (by rw [he_v100]; rfl) h_v99 hinv48 h64 as ⟨v100, s49, hinv49, h_v100⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 dropping h_v99 he_v100 e_v100 v99
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s49 2#u32 (-2) (by scalar_tac) hinv49 h64 as ⟨v101, s50, hinv50, h_v101⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 h_v100 dropping
        step as ⟨e_v102, he_v102⟩
        store_step with Store.builtin_spec_add s50 e_v102 (by rw [he_v102]; rfl) h_v100 h_v101 hinv50 h64 as ⟨v102, s51, hinv51, h_v102⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v88 h_v89 dropping h_v100 h_v101 he_v102 e_v102 v100 v101
        step as ⟨e_v103, he_v103⟩
        store_step with Store.builtin_spec_extract s51 e_v103 (by rw [he_v103]; rfl) h_v88 h_v89 h_v102 hinv51 h64 as ⟨v103, s52, hinv52, h_v103⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping h_v102 h_v88 h_v89 he_v103 e_v103 v102 v88 v89
        ite_done hinv52 hG with (eo_ite_true_rep _ hx_79 h_v103)
      · ite_branch hbv_79
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v104, s40, hinv40, h_v104⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping
        have h_ite_v111 := (show if_5_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v4 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_5_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s40
          rcases Store.boolean_value_term h_a0 with ⟨hx_105, hbv_105⟩ | ⟨hx_105, hbv_105⟩ | ⟨hx_105, hbv_105⟩
          · ite_branch hbv_105
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v105, s41, hinv41, h_v105⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v106, s42, hinv42, h_v106⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 h_v105 dropping
            step as ⟨e_v107, he_v107⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v107 (by rw [he_v107]; rfl) h_v106 h_v4 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v107, s43, hinv43, h_v107⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 h_v105 dropping h_v106 he_v107 e_v107 v106
            step as ⟨e_v108, he_v108⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v108 (by rw [he_v108]; rfl) h_v105 h_v107 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v108, s44, hinv44, h_v108⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 dropping h_v105 h_v107 he_v108 e_v108 v105 v107
            ite_done hinv44 hG with (eo_ite_true_rep _ hx_105 h_v108)
          · ite_branch hbv_105
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v109, s41, hinv41, h_v109⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 dropping
            step as ⟨e_v110, he_v110⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v110 (by rw [he_v110]; rfl) h_v109 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v110, s42, hinv42, h_v110⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 dropping h_v109 he_v110 e_v110 v109
            ite_done hinv42 hG with (eo_ite_false_rep _ hx_105 h_v110)
          · ite_branch hbv_105
            ite_stuck hinv40 hG with hx_105)
        store_step with h_ite_v111 as ⟨v111, s41, hinv41, h_v111⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 dropping h_ite_v111
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by scalar_tac) hinv41 h64 as ⟨v112, s42, hinv42, h_v112⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v104 h_v111 dropping
        step as ⟨e_v113, he_v113⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v113 (by rw [he_v113]; rfl) h_v104 h_v111 h_v112 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v113, s43, hinv43, h_v113⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping h_v104 h_v111 h_v112 he_v113 e_v113 v104 v111 v112
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by scalar_tac) hinv43 h64 as ⟨v114, s44, hinv44, h_v114⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v115, s45, hinv45, h_v115⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 dropping
        have h_ite_v122 := (show if_6_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v4 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_6_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s45
          rcases Store.boolean_value_term h_a0 with ⟨hx_116, hbv_116⟩ | ⟨hx_116, hbv_116⟩ | ⟨hx_116, hbv_116⟩
          · ite_branch hbv_116
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v116, s46, hinv46, h_v116⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v117, s47, hinv47, h_v117⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 h_v116 dropping
            step as ⟨e_v118, he_v118⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v118 (by rw [he_v118]; rfl) h_v117 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v118, s48, hinv48, h_v118⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 h_v116 dropping h_v117 he_v118 e_v118 v117
            step as ⟨e_v119, he_v119⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v119 (by rw [he_v119]; rfl) h_v116 h_v118 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v119, s49, hinv49, h_v119⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 dropping h_v116 h_v118 he_v119 e_v119 v116 v118
            ite_done hinv49 hG with (eo_ite_true_rep _ hx_116 h_v119)
          · ite_branch hbv_116
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v120, s46, hinv46, h_v120⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 dropping
            step as ⟨e_v121, he_v121⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v121 (by rw [he_v121]; rfl) h_v120 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v121, s47, hinv47, h_v121⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 dropping h_v120 he_v121 e_v121 v120
            ite_done hinv47 hG with (eo_ite_false_rep _ hx_116 h_v121)
          · ite_branch hbv_116
            ite_stuck hinv45 hG with hx_116)
        store_step with h_ite_v122 as ⟨v122, s46, hinv46, h_v122⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 dropping h_ite_v122
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by scalar_tac) hinv46 h64 as ⟨v123, s47, hinv47, h_v123⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 h_v115 h_v122 dropping
        step as ⟨e_v124, he_v124⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v124 (by rw [he_v124]; rfl) h_v115 h_v122 h_v123 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v124, s48, hinv48, h_v124⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 dropping h_v115 h_v122 h_v123 he_v124 e_v124 v115 v122 v123
        step as ⟨e_v125, he_v125⟩
        store_step with Store.builtin_spec_len s48 e_v125 (by rw [he_v125]; rfl) h_v124 hinv48 h64 as ⟨v125, s49, hinv49, h_v125⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 h_v113 h_v114 dropping h_v124 he_v125 e_v125 v124
        step as ⟨e_v126, he_v126⟩
        store_step with Store.builtin_spec_extract s49 e_v126 (by rw [he_v126]; rfl) h_v113 h_v114 h_v125 hinv49 h64 as ⟨v126, s50, hinv50, h_v126⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping h_v113 h_v114 h_v125 he_v126 e_v126 v113 v114 v125
        ite_done hinv50 hG with (eo_ite_false_rep _ hx_79 h_v126)
      · ite_branch hbv_79
        ite_stuck hinv39 hG with hx_79)
    store_step with h_ite_v127 as ⟨v127, s40, hinv40, h_v127⟩ growing hG carrying h_a0 h_v4 h_v77 h_v78 dropping h_ite_v127
    step as ⟨e_v128, he_v128⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v128 (by rw [he_v128]; rfl) h_v78 h_v127 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v128, s41, hinv41, h_v128⟩ growing hG carrying h_a0 h_v4 h_v77 dropping h_v127 h_v78 he_v128 e_v128 v127 v78
    store_step with ih.eo__24str_5fflatten s41 v128 _ hinv41 h64 (hG.rem hrem) h_v128 as ⟨v129, s42, hinv42, h_v129⟩ growing hG carrying h_a0 h_v4 h_v77 dropping h_v128 v128
    step as ⟨e_v130, he_v130⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s42 e_v130 (by rw [he_v130]; rfl) h_v77 h_v129 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v130, s43, hinv43, h_v130⟩ growing hG carrying h_a0 h_v4 dropping h_v129 h_v77 he_v130 e_v130 v129 v77
    ite_done hinv43 hG with (eo_ite_true_rep _ hx_77 h_v130)
  · ite_branch hbv_77
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v131, s38, hinv38, h_v131⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v180 := (show if_14_eo__24eo_5fprog_5fconcat_5fcprop s38 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s38.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_14_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s38
      rcases Store.boolean_value_term h_a0 with ⟨hx_132, hbv_132⟩ | ⟨hx_132, hbv_132⟩ | ⟨hx_132, hbv_132⟩
      · ite_branch hbv_132
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v132, s39, hinv39, h_v132⟩ growing hG carrying h_a0 h_v4 h_v131 dropping
        have h_ite_v139 := (show if_9_eo__24eo_5fprog_5fconcat_5fcprop s39 a0 v4 ⦃ r s' => s'.Inv ∧ s39.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_9_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s39
          rcases Store.boolean_value_term h_a0 with ⟨hx_133, hbv_133⟩ | ⟨hx_133, hbv_133⟩ | ⟨hx_133, hbv_133⟩
          · ite_branch hbv_133
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v133, s40, hinv40, h_v133⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v134, s41, hinv41, h_v134⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 h_v133 dropping
            step as ⟨e_v135, he_v135⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v135 (by rw [he_v135]; rfl) h_v134 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v135, s42, hinv42, h_v135⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 h_v133 dropping h_v134 he_v135 e_v135 v134
            step as ⟨e_v136, he_v136⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s42 e_v136 (by rw [he_v136]; rfl) h_v133 h_v135 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v136, s43, hinv43, h_v136⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 dropping h_v133 h_v135 he_v136 e_v136 v133 v135
            ite_done hinv43 hG with (eo_ite_true_rep _ hx_133 h_v136)
          · ite_branch hbv_133
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v137, s40, hinv40, h_v137⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 dropping
            step as ⟨e_v138, he_v138⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v138 (by rw [he_v138]; rfl) h_v137 h_v4 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v138, s41, hinv41, h_v138⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 dropping h_v137 he_v138 e_v138 v137
            ite_done hinv41 hG with (eo_ite_false_rep _ hx_133 h_v138)
          · ite_branch hbv_133
            ite_stuck hinv39 hG with hx_133)
        store_step with h_ite_v139 as ⟨v139, s40, hinv40, h_v139⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 dropping h_ite_v139
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v140, s41, hinv41, h_v140⟩ growing hG carrying h_a0 h_v4 h_v131 h_v132 h_v139 dropping
        step as ⟨e_v141, he_v141⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s41 e_v141 (by rw [he_v141]; rfl) h_v132 h_v139 h_v140 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v141, s42, hinv42, h_v141⟩ growing hG carrying h_a0 h_v4 h_v131 dropping h_v132 h_v139 h_v140 he_v141 e_v141 v132 v139 v140
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s42 0#u32 (0) (by scalar_tac) hinv42 h64 as ⟨v142, s43, hinv43, h_v142⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v143, s44, hinv44, h_v143⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 dropping
        have h_ite_v150 := (show if_10_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_10_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s44
          rcases Store.boolean_value_term h_a0 with ⟨hx_144, hbv_144⟩ | ⟨hx_144, hbv_144⟩ | ⟨hx_144, hbv_144⟩
          · ite_branch hbv_144
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v144, s45, hinv45, h_v144⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v145, s46, hinv46, h_v145⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 h_v144 dropping
            step as ⟨e_v146, he_v146⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v146 (by rw [he_v146]; rfl) h_v145 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v146, s47, hinv47, h_v146⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 h_v144 dropping h_v145 he_v146 e_v146 v145
            step as ⟨e_v147, he_v147⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v147 (by rw [he_v147]; rfl) h_v144 h_v146 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v147, s48, hinv48, h_v147⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 dropping h_v144 h_v146 he_v147 e_v147 v144 v146
            ite_done hinv48 hG with (eo_ite_true_rep _ hx_144 h_v147)
          · ite_branch hbv_144
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v148, s45, hinv45, h_v148⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 dropping
            step as ⟨e_v149, he_v149⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v149 (by rw [he_v149]; rfl) h_v148 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v149, s46, hinv46, h_v149⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 dropping h_v148 he_v149 e_v149 v148
            ite_done hinv46 hG with (eo_ite_false_rep _ hx_144 h_v149)
          · ite_branch hbv_144
            ite_stuck hinv44 hG with hx_144)
        store_step with h_ite_v150 as ⟨v150, s45, hinv45, h_v150⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 dropping h_ite_v150
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v151, s46, hinv46, h_v151⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v143 h_v150 dropping
        step as ⟨e_v152, he_v152⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v152 (by rw [he_v152]; rfl) h_v143 h_v150 h_v151 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v152, s47, hinv47, h_v152⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 dropping h_v143 h_v150 h_v151 he_v152 e_v152 v143 v150 v151
        step as ⟨e_v153, he_v153⟩
        store_step with Store.builtin_spec_len s47 e_v153 (by rw [he_v153]; rfl) h_v152 hinv47 h64 as ⟨v153, s48, hinv48, h_v153⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 dropping h_v152 he_v153 e_v153 v152
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s48 2#u32 (-2) (by scalar_tac) hinv48 h64 as ⟨v154, s49, hinv49, h_v154⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 h_v153 dropping
        step as ⟨e_v155, he_v155⟩
        store_step with Store.builtin_spec_add s49 e_v155 (by rw [he_v155]; rfl) h_v153 h_v154 hinv49 h64 as ⟨v155, s50, hinv50, h_v155⟩ growing hG carrying h_a0 h_v4 h_v131 h_v141 h_v142 dropping h_v153 h_v154 he_v155 e_v155 v153 v154
        step as ⟨e_v156, he_v156⟩
        store_step with Store.builtin_spec_extract s50 e_v156 (by rw [he_v156]; rfl) h_v141 h_v142 h_v155 hinv50 h64 as ⟨v156, s51, hinv51, h_v156⟩ growing hG carrying h_a0 h_v4 h_v131 dropping h_v141 h_v142 h_v155 he_v156 hinv50 e_v156 s50 v141 v142 v155
        ite_done hinv51 hG with (eo_ite_true_rep _ hx_132 h_v156)
      · ite_branch hbv_132
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v157, s39, hinv39, h_v157⟩ growing hG carrying h_a0 h_v4 h_v131 dropping
        have h_ite_v164 := (show if_11_eo__24eo_5fprog_5fconcat_5fcprop s39 a0 v4 ⦃ r s' => s'.Inv ∧ s39.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_11_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s39
          rcases Store.boolean_value_term h_a0 with ⟨hx_158, hbv_158⟩ | ⟨hx_158, hbv_158⟩ | ⟨hx_158, hbv_158⟩
          · ite_branch hbv_158
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v158, s40, hinv40, h_v158⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v159, s41, hinv41, h_v159⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 h_v158 dropping
            step as ⟨e_v160, he_v160⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v160 (by rw [he_v160]; rfl) h_v159 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v160, s42, hinv42, h_v160⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 h_v158 dropping h_v159 he_v160 e_v160 v159
            step as ⟨e_v161, he_v161⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s42 e_v161 (by rw [he_v161]; rfl) h_v158 h_v160 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v161, s43, hinv43, h_v161⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 dropping h_v158 h_v160 he_v161 e_v161 v158 v160
            ite_done hinv43 hG with (eo_ite_true_rep _ hx_158 h_v161)
          · ite_branch hbv_158
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v162, s40, hinv40, h_v162⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 dropping
            step as ⟨e_v163, he_v163⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v163 (by rw [he_v163]; rfl) h_v162 h_v4 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v163, s41, hinv41, h_v163⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 dropping h_v162 he_v163 e_v163 v162
            ite_done hinv41 hG with (eo_ite_false_rep _ hx_158 h_v163)
          · ite_branch hbv_158
            ite_stuck hinv39 hG with hx_158)
        store_step with h_ite_v164 as ⟨v164, s40, hinv40, h_v164⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 dropping h_ite_v164
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v165, s41, hinv41, h_v165⟩ growing hG carrying h_a0 h_v4 h_v131 h_v157 h_v164 dropping
        step as ⟨e_v166, he_v166⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s41 e_v166 (by rw [he_v166]; rfl) h_v157 h_v164 h_v165 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v166, s42, hinv42, h_v166⟩ growing hG carrying h_a0 h_v4 h_v131 dropping h_v157 h_v164 h_v165 he_v166 e_v166 v157 v164 v165
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s42 1#u32 (1) (by scalar_tac) hinv42 h64 as ⟨v167, s43, hinv43, h_v167⟩ growing hG carrying h_a0 h_v4 h_v131 h_v166 dropping hinv42 s42
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v168, s44, hinv44, h_v168⟩ growing hG carrying h_a0 h_v4 h_v131 h_v166 h_v167 dropping hinv43 s43
        have h_ite_v175 := (show if_12_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_12_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s44
          rcases Store.boolean_value_term h_a0 with ⟨hx_169, hbv_169⟩ | ⟨hx_169, hbv_169⟩ | ⟨hx_169, hbv_169⟩
          · ite_branch hbv_169
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v169, s45, hinv45, h_v169⟩ growing hG carrying h_v4 h_v131 h_v166 h_v167 h_v168 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v170, s46, hinv46, h_v170⟩ growing hG carrying h_v4 h_v131 h_v166 h_v167 h_v168 h_v169 dropping
            step as ⟨e_v171, he_v171⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v171 (by rw [he_v171]; rfl) h_v170 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v171, s47, hinv47, h_v171⟩ growing hG carrying h_v4 h_v131 h_v166 h_v167 h_v168 h_v169 dropping h_v170 he_v171 e_v171 v170
            step as ⟨e_v172, he_v172⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v172 (by rw [he_v172]; rfl) h_v169 h_v171 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v172, s48, hinv48, h_v172⟩ growing hG carrying h_v4 h_v131 h_v166 h_v167 h_v168 dropping h_v169 h_v171 he_v172 e_v172 v169 v171
            ite_done hinv48 hG with (eo_ite_true_rep _ hx_169 h_v172)
          · ite_branch hbv_169
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v173, s45, hinv45, h_v173⟩ growing hG carrying h_v4 h_v131 h_v166 h_v167 h_v168 dropping h_a0
            step as ⟨e_v174, he_v174⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v174 (by rw [he_v174]; rfl) h_v173 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v174, s46, hinv46, h_v174⟩ growing hG carrying h_v131 h_v166 h_v167 h_v168 dropping h_v173 h_v4 he_v174 e_v174 v173 v4
            ite_done hinv46 hG with (eo_ite_false_rep _ hx_169 h_v174)
          · ite_branch hbv_169
            ite_stuck hinv44 hG with hx_169)
        store_step with h_ite_v175 as ⟨v175, s45, hinv45, h_v175⟩ growing hG carrying h_v131 h_v166 h_v167 h_v168 dropping h_a0 h_ite_v175 hinv44 s44 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v176, s46, hinv46, h_v176⟩ growing hG carrying h_v131 h_v166 h_v167 h_v168 h_v175 dropping hinv45 s45
        step as ⟨e_v177, he_v177⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v177 (by rw [he_v177]; rfl) h_v168 h_v175 h_v176 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s47, hinv47, h_v177⟩ growing hG carrying h_v131 h_v166 h_v167 dropping h_v168 h_v175 h_v176 he_v177 hinv46 e_v177 s46 v168 v175 v176
        step as ⟨e_v178, he_v178⟩
        store_step with Store.builtin_spec_len s47 e_v178 (by rw [he_v178]; rfl) h_v177 hinv47 h64 as ⟨v178, s48, hinv48, h_v178⟩ growing hG carrying h_v131 h_v166 h_v167 dropping h_v177 he_v178 hinv47 e_v178 s47 v177
        step as ⟨e_v179, he_v179⟩
        store_step with Store.builtin_spec_extract s48 e_v179 (by rw [he_v179]; rfl) h_v166 h_v167 h_v178 hinv48 h64 as ⟨v179, s49, hinv49, h_v179⟩ growing hG carrying h_v131 dropping h_v166 h_v167 h_v178 he_v179 hinv48 e_v179 s48 v166 v167 v178
        ite_done hinv49 hG with (eo_ite_false_rep _ hx_132 h_v179)
      · ite_branch hbv_132
        ite_stuck hinv38 hG with hx_132)
    store_step with h_ite_v180 as ⟨v180, s39, hinv39, h_v180⟩ growing hG carrying h_v131 dropping h_a0 h_ite_v180 hinv38 s38 v4
    step as ⟨e_v181, he_v181⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s39 e_v181 (by rw [he_v181]; rfl) h_v131 h_v180 hinv39 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v181, s40, hinv40, h_v181⟩ growing hG carrying dropping h_v131 h_v180 he_v181 hinv39 e_v181 s39 v131 v180
    store_step with ih.eo__24str_5fflatten s40 v181 _ hinv40 h64 (hG.rem hrem) h_v181 as ⟨v182, s41, hinv41, h_v182⟩ growing hG carrying dropping h_v181 hinv40 s40 v181
    ite_done hinv41 hG with (eo_ite_false_rep _ hx_77 h_v182)
  · ite_branch hbv_77
    ite_stuck hinv37 hG with hx_77

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v212 (n : Nat) (ih : Specs n) (s38 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv38 : s38.Inv) (h64 : Platform64) (hrem : s38.remaining ≤ n) (h_a0 : Represents.rep s38 a0 x_a0) (h_v7 : Represents.rep s38 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_18_eo__24eo_5fprog_5fconcat_5fcprop s38 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s38.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_18_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s38
  rcases Store.boolean_value_term h_a0 with ⟨hx_184, hbv_184⟩ | ⟨hx_184, hbv_184⟩ | ⟨hx_184, hbv_184⟩
  · ite_branch hbv_184
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v184, s39, hinv39, h_v184⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v185, s40, hinv40, h_v185⟩ growing hG carrying h_a0 h_v7 h_v184 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v186, s41, hinv41, h_v186⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 dropping
    have h_ite_v193 := (show if_16_eo__24eo_5fprog_5fconcat_5fcprop s41 a0 v7 ⦃ r s' => s'.Inv ∧ s41.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_16_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s41
      rcases Store.boolean_value_term h_a0 with ⟨hx_187, hbv_187⟩ | ⟨hx_187, hbv_187⟩ | ⟨hx_187, hbv_187⟩
      · ite_branch hbv_187
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v187, s42, hinv42, h_v187⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v188, s43, hinv43, h_v188⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 h_v187 dropping
        step as ⟨e_v189, he_v189⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v189 (by rw [he_v189]; rfl) h_v188 h_v7 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v189, s44, hinv44, h_v189⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 h_v187 dropping h_v188 he_v189 e_v189 v188
        step as ⟨e_v190, he_v190⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s44 e_v190 (by rw [he_v190]; rfl) h_v187 h_v189 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v190, s45, hinv45, h_v190⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 dropping h_v187 h_v189 he_v190 e_v190 v187 v189
        ite_done hinv45 hG with (eo_ite_true_rep _ hx_187 h_v190)
      · ite_branch hbv_187
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v191, s42, hinv42, h_v191⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 dropping
        step as ⟨e_v192, he_v192⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v192 (by rw [he_v192]; rfl) h_v191 h_v7 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v192, s43, hinv43, h_v192⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 dropping h_v191 he_v192 e_v192 v191
        ite_done hinv43 hG with (eo_ite_false_rep _ hx_187 h_v192)
      · ite_branch hbv_187
        ite_stuck hinv41 hG with hx_187)
    store_step with h_ite_v193 as ⟨v193, s42, hinv42, h_v193⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 dropping h_ite_v193
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s42 1#u32 (1) (by scalar_tac) hinv42 h64 as ⟨v194, s43, hinv43, h_v194⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 h_v186 h_v193 dropping
    step as ⟨e_v195, he_v195⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s43 e_v195 (by rw [he_v195]; rfl) h_v186 h_v193 h_v194 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v195, s44, hinv44, h_v195⟩ growing hG carrying h_a0 h_v7 h_v184 h_v185 dropping h_v186 h_v193 h_v194 he_v195 e_v195 v186 v193 v194
    step as ⟨e_v196, he_v196⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v196 (by rw [he_v196]; rfl) h_v185 h_v195 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v196, s45, hinv45, h_v196⟩ growing hG carrying h_a0 h_v7 h_v184 dropping h_v185 h_v195 he_v196 e_v196 v185 v195
    store_step with ih.eo__24str_5fflatten s45 v196 _ hinv45 h64 (hG.rem hrem) h_v196 as ⟨v197, s46, hinv46, h_v197⟩ growing hG carrying h_a0 h_v7 h_v184 dropping h_v196 v196
    step as ⟨e_v198, he_v198⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v198 (by rw [he_v198]; rfl) h_v184 h_v197 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v198, s47, hinv47, h_v198⟩ growing hG carrying h_a0 h_v7 dropping h_v184 h_v197 he_v198 hinv46 e_v198 s46 v184 v197
    ite_done hinv47 hG with (eo_ite_true_rep _ hx_184 h_v198)
  · ite_branch hbv_184
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v199, s39, hinv39, h_v199⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v200, s40, hinv40, h_v200⟩ growing hG carrying h_a0 h_v7 h_v199 dropping hinv39 s39
    have h_ite_v207 := (show if_17_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v7 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_17_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s40
      rcases Store.boolean_value_term h_a0 with ⟨hx_201, hbv_201⟩ | ⟨hx_201, hbv_201⟩ | ⟨hx_201, hbv_201⟩
      · ite_branch hbv_201
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v201, s41, hinv41, h_v201⟩ growing hG carrying h_v7 h_v199 h_v200 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v202, s42, hinv42, h_v202⟩ growing hG carrying h_v7 h_v199 h_v200 h_v201 dropping
        step as ⟨e_v203, he_v203⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v203 (by rw [he_v203]; rfl) h_v202 h_v7 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v203, s43, hinv43, h_v203⟩ growing hG carrying h_v7 h_v199 h_v200 h_v201 dropping h_v202 he_v203 e_v203 v202
        step as ⟨e_v204, he_v204⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v204 (by rw [he_v204]; rfl) h_v201 h_v203 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v204, s44, hinv44, h_v204⟩ growing hG carrying h_v7 h_v199 h_v200 dropping h_v201 h_v203 he_v204 e_v204 v201 v203
        ite_done hinv44 hG with (eo_ite_true_rep _ hx_201 h_v204)
      · ite_branch hbv_201
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v205, s41, hinv41, h_v205⟩ growing hG carrying h_v7 h_v199 h_v200 dropping h_a0
        step as ⟨e_v206, he_v206⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v206 (by rw [he_v206]; rfl) h_v205 h_v7 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v206, s42, hinv42, h_v206⟩ growing hG carrying h_v199 h_v200 dropping h_v205 h_v7 he_v206 e_v206 v205 v7
        ite_done hinv42 hG with (eo_ite_false_rep _ hx_201 h_v206)
      · ite_branch hbv_201
        ite_stuck hinv40 hG with hx_201)
    store_step with h_ite_v207 as ⟨v207, s41, hinv41, h_v207⟩ growing hG carrying h_v199 h_v200 dropping h_a0 h_ite_v207 hinv40 s40 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s41 1#u32 (1) (by scalar_tac) hinv41 h64 as ⟨v208, s42, hinv42, h_v208⟩ growing hG carrying h_v199 h_v200 h_v207 dropping hinv41 s41
    step as ⟨e_v209, he_v209⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v209 (by rw [he_v209]; rfl) h_v200 h_v207 h_v208 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v209, s43, hinv43, h_v209⟩ growing hG carrying h_v199 dropping h_v200 h_v207 h_v208 he_v209 hinv42 e_v209 s42 v200 v207 v208
    step as ⟨e_v210, he_v210⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v210 (by rw [he_v210]; rfl) h_v199 h_v209 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v210, s44, hinv44, h_v210⟩ growing hG carrying dropping h_v199 h_v209 he_v210 hinv43 e_v210 s43 v199 v209
    store_step with ih.eo__24str_5fflatten s44 v210 _ hinv44 h64 (hG.rem hrem) h_v210 as ⟨v211, s45, hinv45, h_v211⟩ growing hG carrying dropping h_v210 hinv44 s44 v210
    ite_done hinv45 hG with (eo_ite_false_rep _ hx_184 h_v211)
  · ite_branch hbv_184
    ite_stuck hinv38 hG with hx_184

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v324 (n : Nat) (ih : Specs n) (s44 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv44 : s44.Inv) (h64 : Platform64) (hrem : s44.remaining ≤ n) (h_a0 : Represents.rep s44 a0 x_a0) (h_v4 : Represents.rep s44 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_31_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_31_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s44
  rcases Store.boolean_value_term h_a0 with ⟨hx_218, hbv_218⟩ | ⟨hx_218, hbv_218⟩ | ⟨hx_218, hbv_218⟩
  · ite_branch hbv_218
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v218, s45, hinv45, h_v218⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v219, s46, hinv46, h_v219⟩ growing hG carrying h_a0 h_v4 h_v218 dropping
    have h_ite_v268 := (show if_24_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_24_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s46
      rcases Store.boolean_value_term h_a0 with ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩
      · ite_branch hbv_220
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v220, s47, hinv47, h_v220⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping
        have h_ite_v227 := (show if_19_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v4 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_19_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s47
          rcases Store.boolean_value_term h_a0 with ⟨hx_221, hbv_221⟩ | ⟨hx_221, hbv_221⟩ | ⟨hx_221, hbv_221⟩
          · ite_branch hbv_221
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v221, s48, hinv48, h_v221⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v222, s49, hinv49, h_v222⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 h_v221 dropping
            step as ⟨e_v223, he_v223⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v223 (by rw [he_v223]; rfl) h_v222 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v223, s50, hinv50, h_v223⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 h_v221 dropping h_v222 he_v223 e_v223 v222
            step as ⟨e_v224, he_v224⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v224 (by rw [he_v224]; rfl) h_v221 h_v223 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v224, s51, hinv51, h_v224⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 dropping h_v221 h_v223 he_v224 e_v224 v221 v223
            ite_done hinv51 hG with (eo_ite_true_rep _ hx_221 h_v224)
          · ite_branch hbv_221
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v225, s48, hinv48, h_v225⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 dropping
            step as ⟨e_v226, he_v226⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v226 (by rw [he_v226]; rfl) h_v225 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v226, s49, hinv49, h_v226⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 dropping h_v225 he_v226 e_v226 v225
            ite_done hinv49 hG with (eo_ite_false_rep _ hx_221 h_v226)
          · ite_branch hbv_221
            ite_stuck hinv47 hG with hx_221)
        store_step with h_ite_v227 as ⟨v227, s48, hinv48, h_v227⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 dropping h_ite_v227
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by scalar_tac) hinv48 h64 as ⟨v228, s49, hinv49, h_v228⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v220 h_v227 dropping
        step as ⟨e_v229, he_v229⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v229 (by rw [he_v229]; rfl) h_v220 h_v227 h_v228 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v229, s50, hinv50, h_v229⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping h_v220 h_v227 h_v228 he_v229 e_v229 v220 v227 v228
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by scalar_tac) hinv50 h64 as ⟨v230, s51, hinv51, h_v230⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v231, s52, hinv52, h_v231⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 dropping
        have h_ite_v238 := (show if_20_eo__24eo_5fprog_5fconcat_5fcprop s52 a0 v4 ⦃ r s' => s'.Inv ∧ s52.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_20_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s52
          rcases Store.boolean_value_term h_a0 with ⟨hx_232, hbv_232⟩ | ⟨hx_232, hbv_232⟩ | ⟨hx_232, hbv_232⟩
          · ite_branch hbv_232
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s52 hinv52 h64 as ⟨v232, s53, hinv53, h_v232⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s53 hinv53 h64 as ⟨v233, s54, hinv54, h_v233⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 h_v232 dropping
            step as ⟨e_v234, he_v234⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s54 e_v234 (by rw [he_v234]; rfl) h_v233 h_v4 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v234, s55, hinv55, h_v234⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 h_v232 dropping h_v233 he_v234 e_v234 v233
            step as ⟨e_v235, he_v235⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s55 e_v235 (by rw [he_v235]; rfl) h_v232 h_v234 hinv55 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v235, s56, hinv56, h_v235⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 dropping h_v232 h_v234 he_v235 e_v235 v232 v234
            ite_done hinv56 hG with (eo_ite_true_rep _ hx_232 h_v235)
          · ite_branch hbv_232
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s52 hinv52 h64 as ⟨v236, s53, hinv53, h_v236⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 dropping
            step as ⟨e_v237, he_v237⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v237 (by rw [he_v237]; rfl) h_v236 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v237, s54, hinv54, h_v237⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 dropping h_v236 he_v237 e_v237 v236
            ite_done hinv54 hG with (eo_ite_false_rep _ hx_232 h_v237)
          · ite_branch hbv_232
            ite_stuck hinv52 hG with hx_232)
        store_step with h_ite_v238 as ⟨v238, s53, hinv53, h_v238⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 dropping h_ite_v238
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s53 0#u32 (0) (by scalar_tac) hinv53 h64 as ⟨v239, s54, hinv54, h_v239⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v231 h_v238 dropping
        step as ⟨e_v240, he_v240⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s54 e_v240 (by rw [he_v240]; rfl) h_v231 h_v238 h_v239 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v240, s55, hinv55, h_v240⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 dropping h_v231 h_v238 h_v239 he_v240 e_v240 v231 v238 v239
        step as ⟨e_v241, he_v241⟩
        store_step with Store.builtin_spec_len s55 e_v241 (by rw [he_v241]; rfl) h_v240 hinv55 h64 as ⟨v241, s56, hinv56, h_v241⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 dropping h_v240 he_v241 e_v241 v240
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s56 2#u32 (-2) (by scalar_tac) hinv56 h64 as ⟨v242, s57, hinv57, h_v242⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 h_v241 dropping
        step as ⟨e_v243, he_v243⟩
        store_step with Store.builtin_spec_add s57 e_v243 (by rw [he_v243]; rfl) h_v241 h_v242 hinv57 h64 as ⟨v243, s58, hinv58, h_v243⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v229 h_v230 dropping h_v241 h_v242 he_v243 e_v243 v241 v242
        step as ⟨e_v244, he_v244⟩
        store_step with Store.builtin_spec_extract s58 e_v244 (by rw [he_v244]; rfl) h_v229 h_v230 h_v243 hinv58 h64 as ⟨v244, s59, hinv59, h_v244⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping h_v229 h_v230 h_v243 he_v244 e_v244 v229 v230 v243
        ite_done hinv59 hG with (eo_ite_true_rep _ hx_220 h_v244)
      · ite_branch hbv_220
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v245, s47, hinv47, h_v245⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping
        have h_ite_v252 := (show if_21_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v4 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_21_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s47
          rcases Store.boolean_value_term h_a0 with ⟨hx_246, hbv_246⟩ | ⟨hx_246, hbv_246⟩ | ⟨hx_246, hbv_246⟩
          · ite_branch hbv_246
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v246, s48, hinv48, h_v246⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v247, s49, hinv49, h_v247⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 h_v246 dropping
            step as ⟨e_v248, he_v248⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v248 (by rw [he_v248]; rfl) h_v247 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v248, s50, hinv50, h_v248⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 h_v246 dropping h_v247 he_v248 e_v248 v247
            step as ⟨e_v249, he_v249⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v249 (by rw [he_v249]; rfl) h_v246 h_v248 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v249, s51, hinv51, h_v249⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 dropping h_v246 h_v248 he_v249 e_v249 v246 v248
            ite_done hinv51 hG with (eo_ite_true_rep _ hx_246 h_v249)
          · ite_branch hbv_246
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v250, s48, hinv48, h_v250⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 dropping
            step as ⟨e_v251, he_v251⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v251 (by rw [he_v251]; rfl) h_v250 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v251, s49, hinv49, h_v251⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 dropping h_v250 he_v251 e_v251 v250
            ite_done hinv49 hG with (eo_ite_false_rep _ hx_246 h_v251)
          · ite_branch hbv_246
            ite_stuck hinv47 hG with hx_246)
        store_step with h_ite_v252 as ⟨v252, s48, hinv48, h_v252⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 dropping h_ite_v252
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by scalar_tac) hinv48 h64 as ⟨v253, s49, hinv49, h_v253⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v245 h_v252 dropping
        step as ⟨e_v254, he_v254⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v254 (by rw [he_v254]; rfl) h_v245 h_v252 h_v253 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v254, s50, hinv50, h_v254⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping h_v245 h_v252 h_v253 he_v254 e_v254 v245 v252 v253
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s50 1#u32 (1) (by scalar_tac) hinv50 h64 as ⟨v255, s51, hinv51, h_v255⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v256, s52, hinv52, h_v256⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 dropping
        have h_ite_v263 := (show if_22_eo__24eo_5fprog_5fconcat_5fcprop s52 a0 v4 ⦃ r s' => s'.Inv ∧ s52.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_22_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s52
          rcases Store.boolean_value_term h_a0 with ⟨hx_257, hbv_257⟩ | ⟨hx_257, hbv_257⟩ | ⟨hx_257, hbv_257⟩
          · ite_branch hbv_257
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s52 hinv52 h64 as ⟨v257, s53, hinv53, h_v257⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s53 hinv53 h64 as ⟨v258, s54, hinv54, h_v258⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 h_v257 dropping
            step as ⟨e_v259, he_v259⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s54 e_v259 (by rw [he_v259]; rfl) h_v258 h_v4 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v259, s55, hinv55, h_v259⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 h_v257 dropping h_v258 he_v259 e_v259 v258
            step as ⟨e_v260, he_v260⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s55 e_v260 (by rw [he_v260]; rfl) h_v257 h_v259 hinv55 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v260, s56, hinv56, h_v260⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 dropping h_v257 h_v259 he_v260 e_v260 v257 v259
            ite_done hinv56 hG with (eo_ite_true_rep _ hx_257 h_v260)
          · ite_branch hbv_257
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s52 hinv52 h64 as ⟨v261, s53, hinv53, h_v261⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 dropping
            step as ⟨e_v262, he_v262⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v262 (by rw [he_v262]; rfl) h_v261 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v262, s54, hinv54, h_v262⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 dropping h_v261 he_v262 e_v262 v261
            ite_done hinv54 hG with (eo_ite_false_rep _ hx_257 h_v262)
          · ite_branch hbv_257
            ite_stuck hinv52 hG with hx_257)
        store_step with h_ite_v263 as ⟨v263, s53, hinv53, h_v263⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 dropping h_ite_v263
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s53 0#u32 (0) (by scalar_tac) hinv53 h64 as ⟨v264, s54, hinv54, h_v264⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 h_v256 h_v263 dropping
        step as ⟨e_v265, he_v265⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s54 e_v265 (by rw [he_v265]; rfl) h_v256 h_v263 h_v264 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v265, s55, hinv55, h_v265⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 dropping h_v256 h_v263 h_v264 he_v265 e_v265 v256 v263 v264
        step as ⟨e_v266, he_v266⟩
        store_step with Store.builtin_spec_len s55 e_v266 (by rw [he_v266]; rfl) h_v265 hinv55 h64 as ⟨v266, s56, hinv56, h_v266⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 h_v254 h_v255 dropping h_v265 he_v266 e_v266 v265
        step as ⟨e_v267, he_v267⟩
        store_step with Store.builtin_spec_extract s56 e_v267 (by rw [he_v267]; rfl) h_v254 h_v255 h_v266 hinv56 h64 as ⟨v267, s57, hinv57, h_v267⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping h_v254 h_v255 h_v266 he_v267 e_v267 v254 v255 v266
        ite_done hinv57 hG with (eo_ite_false_rep _ hx_220 h_v267)
      · ite_branch hbv_220
        ite_stuck hinv46 hG with hx_220)
    store_step with h_ite_v268 as ⟨v268, s47, hinv47, h_v268⟩ growing hG carrying h_a0 h_v4 h_v218 h_v219 dropping h_ite_v268
    step as ⟨e_v269, he_v269⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v269 (by rw [he_v269]; rfl) h_v219 h_v268 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v269, s48, hinv48, h_v269⟩ growing hG carrying h_a0 h_v4 h_v218 dropping h_v219 h_v268 he_v269 e_v269 v219 v268
    store_step with ih.eo__24str_5fflatten s48 v269 _ hinv48 h64 (hG.rem hrem) h_v269 as ⟨v270, s49, hinv49, h_v270⟩ growing hG carrying h_a0 h_v4 h_v218 dropping h_v269 v269
    step as ⟨e_v271, he_v271⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v271 (by rw [he_v271]; rfl) h_v218 h_v270 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v271, s50, hinv50, h_v271⟩ growing hG carrying h_a0 h_v4 dropping h_v218 h_v270 he_v271 e_v271 v218 v270
    ite_done hinv50 hG with (eo_ite_true_rep _ hx_218 h_v271)
  · ite_branch hbv_218
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v272, s45, hinv45, h_v272⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v321 := (show if_30_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_30_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s45
      rcases Store.boolean_value_term h_a0 with ⟨hx_273, hbv_273⟩ | ⟨hx_273, hbv_273⟩ | ⟨hx_273, hbv_273⟩
      · ite_branch hbv_273
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v273, s46, hinv46, h_v273⟩ growing hG carrying h_a0 h_v4 h_v272 dropping
        have h_ite_v280 := (show if_25_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_25_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s46
          rcases Store.boolean_value_term h_a0 with ⟨hx_274, hbv_274⟩ | ⟨hx_274, hbv_274⟩ | ⟨hx_274, hbv_274⟩
          · ite_branch hbv_274
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v274, s47, hinv47, h_v274⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v275, s48, hinv48, h_v275⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 h_v274 dropping
            step as ⟨e_v276, he_v276⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v276 (by rw [he_v276]; rfl) h_v275 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v276, s49, hinv49, h_v276⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 h_v274 dropping h_v275 he_v276 e_v276 v275
            step as ⟨e_v277, he_v277⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v277 (by rw [he_v277]; rfl) h_v274 h_v276 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v277, s50, hinv50, h_v277⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 dropping h_v274 h_v276 he_v277 e_v277 v274 v276
            ite_done hinv50 hG with (eo_ite_true_rep _ hx_274 h_v277)
          · ite_branch hbv_274
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v278, s47, hinv47, h_v278⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 dropping
            step as ⟨e_v279, he_v279⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v279 (by rw [he_v279]; rfl) h_v278 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v279, s48, hinv48, h_v279⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 dropping h_v278 he_v279 e_v279 v278
            ite_done hinv48 hG with (eo_ite_false_rep _ hx_274 h_v279)
          · ite_branch hbv_274
            ite_stuck hinv46 hG with hx_274)
        store_step with h_ite_v280 as ⟨v280, s47, hinv47, h_v280⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 dropping h_ite_v280
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by scalar_tac) hinv47 h64 as ⟨v281, s48, hinv48, h_v281⟩ growing hG carrying h_a0 h_v4 h_v272 h_v273 h_v280 dropping
        step as ⟨e_v282, he_v282⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s48 e_v282 (by rw [he_v282]; rfl) h_v273 h_v280 h_v281 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v282, s49, hinv49, h_v282⟩ growing hG carrying h_a0 h_v4 h_v272 dropping h_v273 h_v280 h_v281 he_v282 e_v282 v273 v280 v281
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by scalar_tac) hinv49 h64 as ⟨v283, s50, hinv50, h_v283⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v284, s51, hinv51, h_v284⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 dropping
        have h_ite_v291 := (show if_26_eo__24eo_5fprog_5fconcat_5fcprop s51 a0 v4 ⦃ r s' => s'.Inv ∧ s51.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_26_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s51
          rcases Store.boolean_value_term h_a0 with ⟨hx_285, hbv_285⟩ | ⟨hx_285, hbv_285⟩ | ⟨hx_285, hbv_285⟩
          · ite_branch hbv_285
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v285, s52, hinv52, h_v285⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s52 hinv52 h64 as ⟨v286, s53, hinv53, h_v286⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 h_v285 dropping
            step as ⟨e_v287, he_v287⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v287 (by rw [he_v287]; rfl) h_v286 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v287, s54, hinv54, h_v287⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 h_v285 dropping h_v286 he_v287 e_v287 v286
            step as ⟨e_v288, he_v288⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v288 (by rw [he_v288]; rfl) h_v285 h_v287 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v288, s55, hinv55, h_v288⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 dropping h_v285 h_v287 he_v288 e_v288 v285 v287
            ite_done hinv55 hG with (eo_ite_true_rep _ hx_285 h_v288)
          · ite_branch hbv_285
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v289, s52, hinv52, h_v289⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 dropping
            step as ⟨e_v290, he_v290⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v290 (by rw [he_v290]; rfl) h_v289 h_v4 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v290, s53, hinv53, h_v290⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 dropping h_v289 he_v290 e_v290 v289
            ite_done hinv53 hG with (eo_ite_false_rep _ hx_285 h_v290)
          · ite_branch hbv_285
            ite_stuck hinv51 hG with hx_285)
        store_step with h_ite_v291 as ⟨v291, s52, hinv52, h_v291⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 dropping h_ite_v291
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s52 0#u32 (0) (by scalar_tac) hinv52 h64 as ⟨v292, s53, hinv53, h_v292⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v284 h_v291 dropping
        step as ⟨e_v293, he_v293⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s53 e_v293 (by rw [he_v293]; rfl) h_v284 h_v291 h_v292 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v293, s54, hinv54, h_v293⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 dropping h_v284 h_v291 h_v292 he_v293 e_v293 v284 v291 v292
        step as ⟨e_v294, he_v294⟩
        store_step with Store.builtin_spec_len s54 e_v294 (by rw [he_v294]; rfl) h_v293 hinv54 h64 as ⟨v294, s55, hinv55, h_v294⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 dropping h_v293 he_v294 e_v294 v293
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s55 2#u32 (-2) (by scalar_tac) hinv55 h64 as ⟨v295, s56, hinv56, h_v295⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 h_v294 dropping
        step as ⟨e_v296, he_v296⟩
        store_step with Store.builtin_spec_add s56 e_v296 (by rw [he_v296]; rfl) h_v294 h_v295 hinv56 h64 as ⟨v296, s57, hinv57, h_v296⟩ growing hG carrying h_a0 h_v4 h_v272 h_v282 h_v283 dropping h_v294 h_v295 he_v296 e_v296 v294 v295
        step as ⟨e_v297, he_v297⟩
        store_step with Store.builtin_spec_extract s57 e_v297 (by rw [he_v297]; rfl) h_v282 h_v283 h_v296 hinv57 h64 as ⟨v297, s58, hinv58, h_v297⟩ growing hG carrying h_a0 h_v4 h_v272 dropping h_v282 h_v283 h_v296 he_v297 hinv57 e_v297 s57 v282 v283 v296
        ite_done hinv58 hG with (eo_ite_true_rep _ hx_273 h_v297)
      · ite_branch hbv_273
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v298, s46, hinv46, h_v298⟩ growing hG carrying h_a0 h_v4 h_v272 dropping
        have h_ite_v305 := (show if_27_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_27_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s46
          rcases Store.boolean_value_term h_a0 with ⟨hx_299, hbv_299⟩ | ⟨hx_299, hbv_299⟩ | ⟨hx_299, hbv_299⟩
          · ite_branch hbv_299
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v299, s47, hinv47, h_v299⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v300, s48, hinv48, h_v300⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 h_v299 dropping
            step as ⟨e_v301, he_v301⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v301 (by rw [he_v301]; rfl) h_v300 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v301, s49, hinv49, h_v301⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 h_v299 dropping h_v300 he_v301 e_v301 v300
            step as ⟨e_v302, he_v302⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v302 (by rw [he_v302]; rfl) h_v299 h_v301 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v302, s50, hinv50, h_v302⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 dropping h_v299 h_v301 he_v302 e_v302 v299 v301
            ite_done hinv50 hG with (eo_ite_true_rep _ hx_299 h_v302)
          · ite_branch hbv_299
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v303, s47, hinv47, h_v303⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 dropping
            step as ⟨e_v304, he_v304⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v304 (by rw [he_v304]; rfl) h_v303 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v304, s48, hinv48, h_v304⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 dropping h_v303 he_v304 e_v304 v303
            ite_done hinv48 hG with (eo_ite_false_rep _ hx_299 h_v304)
          · ite_branch hbv_299
            ite_stuck hinv46 hG with hx_299)
        store_step with h_ite_v305 as ⟨v305, s47, hinv47, h_v305⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 dropping h_ite_v305
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by scalar_tac) hinv47 h64 as ⟨v306, s48, hinv48, h_v306⟩ growing hG carrying h_a0 h_v4 h_v272 h_v298 h_v305 dropping
        step as ⟨e_v307, he_v307⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s48 e_v307 (by rw [he_v307]; rfl) h_v298 h_v305 h_v306 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v307, s49, hinv49, h_v307⟩ growing hG carrying h_a0 h_v4 h_v272 dropping h_v298 h_v305 h_v306 he_v307 e_v307 v298 v305 v306
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s49 1#u32 (1) (by scalar_tac) hinv49 h64 as ⟨v308, s50, hinv50, h_v308⟩ growing hG carrying h_a0 h_v4 h_v272 h_v307 dropping hinv49 s49
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v309, s51, hinv51, h_v309⟩ growing hG carrying h_a0 h_v4 h_v272 h_v307 h_v308 dropping hinv50 s50
        have h_ite_v316 := (show if_28_eo__24eo_5fprog_5fconcat_5fcprop s51 a0 v4 ⦃ r s' => s'.Inv ∧ s51.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_28_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s51
          rcases Store.boolean_value_term h_a0 with ⟨hx_310, hbv_310⟩ | ⟨hx_310, hbv_310⟩ | ⟨hx_310, hbv_310⟩
          · ite_branch hbv_310
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v310, s52, hinv52, h_v310⟩ growing hG carrying h_v4 h_v272 h_v307 h_v308 h_v309 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s52 hinv52 h64 as ⟨v311, s53, hinv53, h_v311⟩ growing hG carrying h_v4 h_v272 h_v307 h_v308 h_v309 h_v310 dropping
            step as ⟨e_v312, he_v312⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v312 (by rw [he_v312]; rfl) h_v311 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v312, s54, hinv54, h_v312⟩ growing hG carrying h_v4 h_v272 h_v307 h_v308 h_v309 h_v310 dropping h_v311 he_v312 e_v312 v311
            step as ⟨e_v313, he_v313⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v313 (by rw [he_v313]; rfl) h_v310 h_v312 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v313, s55, hinv55, h_v313⟩ growing hG carrying h_v4 h_v272 h_v307 h_v308 h_v309 dropping h_v310 h_v312 he_v313 e_v313 v310 v312
            ite_done hinv55 hG with (eo_ite_true_rep _ hx_310 h_v313)
          · ite_branch hbv_310
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s51 hinv51 h64 as ⟨v314, s52, hinv52, h_v314⟩ growing hG carrying h_v4 h_v272 h_v307 h_v308 h_v309 dropping h_a0
            step as ⟨e_v315, he_v315⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v315 (by rw [he_v315]; rfl) h_v314 h_v4 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v315, s53, hinv53, h_v315⟩ growing hG carrying h_v272 h_v307 h_v308 h_v309 dropping h_v314 h_v4 he_v315 e_v315 v314 v4
            ite_done hinv53 hG with (eo_ite_false_rep _ hx_310 h_v315)
          · ite_branch hbv_310
            ite_stuck hinv51 hG with hx_310)
        store_step with h_ite_v316 as ⟨v316, s52, hinv52, h_v316⟩ growing hG carrying h_v272 h_v307 h_v308 h_v309 dropping h_a0 h_ite_v316 hinv51 s51 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s52 0#u32 (0) (by scalar_tac) hinv52 h64 as ⟨v317, s53, hinv53, h_v317⟩ growing hG carrying h_v272 h_v307 h_v308 h_v309 h_v316 dropping hinv52 s52
        step as ⟨e_v318, he_v318⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s53 e_v318 (by rw [he_v318]; rfl) h_v309 h_v316 h_v317 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v318, s54, hinv54, h_v318⟩ growing hG carrying h_v272 h_v307 h_v308 dropping h_v309 h_v316 h_v317 he_v318 hinv53 e_v318 s53 v309 v316 v317
        step as ⟨e_v319, he_v319⟩
        store_step with Store.builtin_spec_len s54 e_v319 (by rw [he_v319]; rfl) h_v318 hinv54 h64 as ⟨v319, s55, hinv55, h_v319⟩ growing hG carrying h_v272 h_v307 h_v308 dropping h_v318 he_v319 hinv54 e_v319 s54 v318
        step as ⟨e_v320, he_v320⟩
        store_step with Store.builtin_spec_extract s55 e_v320 (by rw [he_v320]; rfl) h_v307 h_v308 h_v319 hinv55 h64 as ⟨v320, s56, hinv56, h_v320⟩ growing hG carrying h_v272 dropping h_v307 h_v308 h_v319 he_v320 hinv55 e_v320 s55 v307 v308 v319
        ite_done hinv56 hG with (eo_ite_false_rep _ hx_273 h_v320)
      · ite_branch hbv_273
        ite_stuck hinv45 hG with hx_273)
    store_step with h_ite_v321 as ⟨v321, s46, hinv46, h_v321⟩ growing hG carrying h_v272 dropping h_a0 h_ite_v321 hinv45 s45 v4
    step as ⟨e_v322, he_v322⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v322 (by rw [he_v322]; rfl) h_v272 h_v321 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v322, s47, hinv47, h_v322⟩ growing hG carrying dropping h_v272 h_v321 he_v322 hinv46 e_v322 s46 v272 v321
    store_step with ih.eo__24str_5fflatten s47 v322 _ hinv47 h64 (hG.rem hrem) h_v322 as ⟨v323, s48, hinv48, h_v323⟩ growing hG carrying dropping h_v322 hinv47 s47 v322
    ite_done hinv48 hG with (eo_ite_false_rep _ hx_218 h_v323)
  · ite_branch hbv_218
    ite_stuck hinv44 hG with hx_218

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v353 (n : Nat) (ih : Specs n) (s45 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv45 : s45.Inv) (h64 : Platform64) (hrem : s45.remaining ≤ n) (h_a0 : Represents.rep s45 a0 x_a0) (h_v7 : Represents.rep s45 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_34_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_34_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s45
  rcases Store.boolean_value_term h_a0 with ⟨hx_325, hbv_325⟩ | ⟨hx_325, hbv_325⟩ | ⟨hx_325, hbv_325⟩
  · ite_branch hbv_325
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v325, s46, hinv46, h_v325⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v326, s47, hinv47, h_v326⟩ growing hG carrying h_a0 h_v7 h_v325 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v327, s48, hinv48, h_v327⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 dropping
    have h_ite_v334 := (show if_32_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v7 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_32_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s48
      rcases Store.boolean_value_term h_a0 with ⟨hx_328, hbv_328⟩ | ⟨hx_328, hbv_328⟩ | ⟨hx_328, hbv_328⟩
      · ite_branch hbv_328
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v328, s49, hinv49, h_v328⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v329, s50, hinv50, h_v329⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 h_v328 dropping
        step as ⟨e_v330, he_v330⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v330 (by rw [he_v330]; rfl) h_v329 h_v7 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v330, s51, hinv51, h_v330⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 h_v328 dropping h_v329 he_v330 e_v330 v329
        step as ⟨e_v331, he_v331⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v331 (by rw [he_v331]; rfl) h_v328 h_v330 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v331, s52, hinv52, h_v331⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 dropping h_v328 h_v330 he_v331 e_v331 v328 v330
        ite_done hinv52 hG with (eo_ite_true_rep _ hx_328 h_v331)
      · ite_branch hbv_328
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v332, s49, hinv49, h_v332⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 dropping
        step as ⟨e_v333, he_v333⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v333 (by rw [he_v333]; rfl) h_v332 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v333, s50, hinv50, h_v333⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 dropping h_v332 he_v333 e_v333 v332
        ite_done hinv50 hG with (eo_ite_false_rep _ hx_328 h_v333)
      · ite_branch hbv_328
        ite_stuck hinv48 hG with hx_328)
    store_step with h_ite_v334 as ⟨v334, s49, hinv49, h_v334⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 dropping h_ite_v334
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s49 1#u32 (1) (by scalar_tac) hinv49 h64 as ⟨v335, s50, hinv50, h_v335⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 h_v327 h_v334 dropping
    step as ⟨e_v336, he_v336⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v336 (by rw [he_v336]; rfl) h_v327 h_v334 h_v335 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v336, s51, hinv51, h_v336⟩ growing hG carrying h_a0 h_v7 h_v325 h_v326 dropping h_v327 h_v334 h_v335 he_v336 e_v336 v327 v334 v335
    step as ⟨e_v337, he_v337⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v337 (by rw [he_v337]; rfl) h_v326 h_v336 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v337, s52, hinv52, h_v337⟩ growing hG carrying h_a0 h_v7 h_v325 dropping h_v326 h_v336 he_v337 e_v337 v326 v336
    store_step with ih.eo__24str_5fflatten s52 v337 _ hinv52 h64 (hG.rem hrem) h_v337 as ⟨v338, s53, hinv53, h_v338⟩ growing hG carrying h_a0 h_v7 h_v325 dropping h_v337 v337
    step as ⟨e_v339, he_v339⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s53 e_v339 (by rw [he_v339]; rfl) h_v325 h_v338 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v339, s54, hinv54, h_v339⟩ growing hG carrying h_a0 h_v7 dropping h_v325 h_v338 he_v339 hinv53 e_v339 s53 v325 v338
    ite_done hinv54 hG with (eo_ite_true_rep _ hx_325 h_v339)
  · ite_branch hbv_325
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v340, s46, hinv46, h_v340⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v341, s47, hinv47, h_v341⟩ growing hG carrying h_a0 h_v7 h_v340 dropping hinv46 s46
    have h_ite_v348 := (show if_33_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v7 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_33_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s47
      rcases Store.boolean_value_term h_a0 with ⟨hx_342, hbv_342⟩ | ⟨hx_342, hbv_342⟩ | ⟨hx_342, hbv_342⟩
      · ite_branch hbv_342
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v342, s48, hinv48, h_v342⟩ growing hG carrying h_v7 h_v340 h_v341 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v343, s49, hinv49, h_v343⟩ growing hG carrying h_v7 h_v340 h_v341 h_v342 dropping
        step as ⟨e_v344, he_v344⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v344 (by rw [he_v344]; rfl) h_v343 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v344, s50, hinv50, h_v344⟩ growing hG carrying h_v7 h_v340 h_v341 h_v342 dropping h_v343 he_v344 e_v344 v343
        step as ⟨e_v345, he_v345⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v345 (by rw [he_v345]; rfl) h_v342 h_v344 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v345, s51, hinv51, h_v345⟩ growing hG carrying h_v7 h_v340 h_v341 dropping h_v342 h_v344 he_v345 e_v345 v342 v344
        ite_done hinv51 hG with (eo_ite_true_rep _ hx_342 h_v345)
      · ite_branch hbv_342
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v346, s48, hinv48, h_v346⟩ growing hG carrying h_v7 h_v340 h_v341 dropping h_a0
        step as ⟨e_v347, he_v347⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v347 (by rw [he_v347]; rfl) h_v346 h_v7 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v347, s49, hinv49, h_v347⟩ growing hG carrying h_v340 h_v341 dropping h_v346 h_v7 he_v347 e_v347 v346 v7
        ite_done hinv49 hG with (eo_ite_false_rep _ hx_342 h_v347)
      · ite_branch hbv_342
        ite_stuck hinv47 hG with hx_342)
    store_step with h_ite_v348 as ⟨v348, s48, hinv48, h_v348⟩ growing hG carrying h_v340 h_v341 dropping h_a0 h_ite_v348 hinv47 s47 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s48 1#u32 (1) (by scalar_tac) hinv48 h64 as ⟨v349, s49, hinv49, h_v349⟩ growing hG carrying h_v340 h_v341 h_v348 dropping hinv48 s48
    step as ⟨e_v350, he_v350⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v350 (by rw [he_v350]; rfl) h_v341 h_v348 h_v349 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v350, s50, hinv50, h_v350⟩ growing hG carrying h_v340 dropping h_v341 h_v348 h_v349 he_v350 hinv49 e_v350 s49 v341 v348 v349
    step as ⟨e_v351, he_v351⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v351 (by rw [he_v351]; rfl) h_v340 h_v350 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v351, s51, hinv51, h_v351⟩ growing hG carrying dropping h_v340 h_v350 he_v351 hinv50 e_v351 s50 v340 v350
    store_step with ih.eo__24str_5fflatten s51 v351 _ hinv51 h64 (hG.rem hrem) h_v351 as ⟨v352, s52, hinv52, h_v352⟩ growing hG carrying dropping h_v351 hinv51 s51 v351
    ite_done hinv52 hG with (eo_ite_false_rep _ hx_325 h_v352)
  · ite_branch hbv_325
    ite_stuck hinv45 hG with hx_325

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v371 (n : Nat) (ih : Specs n) (s57 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv57 : s57.Inv) (h64 : Platform64) (hrem : s57.remaining ≤ n) (h_a0 : Represents.rep s57 a0 x_a0) (h_v4 : Represents.rep s57 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_35_eo__24eo_5fprog_5fconcat_5fcprop s57 a0 v4 ⦃ r s' => s'.Inv ∧ s57.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_35_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s57
  rcases Store.boolean_value_term h_a0 with ⟨hx_365, hbv_365⟩ | ⟨hx_365, hbv_365⟩ | ⟨hx_365, hbv_365⟩
  · ite_branch hbv_365
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v365, s58, hinv58, h_v365⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s58 hinv58 h64 as ⟨v366, s59, hinv59, h_v366⟩ growing hG carrying h_v4 h_v365 dropping
    step as ⟨e_v367, he_v367⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s59 e_v367 (by rw [he_v367]; rfl) h_v366 h_v4 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v367, s60, hinv60, h_v367⟩ growing hG carrying h_v4 h_v365 dropping h_v366 he_v367 e_v367 v366
    step as ⟨e_v368, he_v368⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s60 e_v368 (by rw [he_v368]; rfl) h_v365 h_v367 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v368, s61, hinv61, h_v368⟩ growing hG carrying h_v4 dropping h_v365 h_v367 he_v368 hinv60 e_v368 s60 v365 v367
    ite_done hinv61 hG with (eo_ite_true_rep _ hx_365 h_v368)
  · ite_branch hbv_365
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v369, s58, hinv58, h_v369⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v370, he_v370⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s58 e_v370 (by rw [he_v370]; rfl) h_v369 h_v4 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v370, s59, hinv59, h_v370⟩ growing hG carrying dropping h_v369 h_v4 he_v370 hinv58 e_v370 s58 v369
    ite_done hinv59 hG with (eo_ite_false_rep _ hx_365 h_v370)
  · ite_branch hbv_365
    ite_stuck hinv57 hG with hx_365

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v384 (n : Nat) (ih : Specs n) (s64 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv64 : s64.Inv) (h64 : Platform64) (hrem : s64.remaining ≤ n) (h_a0 : Represents.rep s64 a0 x_a0) (h_v4 : Represents.rep s64 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_36_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_36_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s64
  rcases Store.boolean_value_term h_a0 with ⟨hx_378, hbv_378⟩ | ⟨hx_378, hbv_378⟩ | ⟨hx_378, hbv_378⟩
  · ite_branch hbv_378
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v378, s65, hinv65, h_v378⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v379, s66, hinv66, h_v379⟩ growing hG carrying h_v4 h_v378 dropping
    step as ⟨e_v380, he_v380⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v380 (by rw [he_v380]; rfl) h_v379 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v380, s67, hinv67, h_v380⟩ growing hG carrying h_v4 h_v378 dropping h_v379 he_v380 e_v380 v379
    step as ⟨e_v381, he_v381⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v381 (by rw [he_v381]; rfl) h_v378 h_v380 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v381, s68, hinv68, h_v381⟩ growing hG carrying h_v4 dropping h_v378 h_v380 he_v381 hinv67 e_v381 s67 v378 v380
    ite_done hinv68 hG with (eo_ite_true_rep _ hx_378 h_v381)
  · ite_branch hbv_378
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v382, s65, hinv65, h_v382⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v383, he_v383⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v383 (by rw [he_v383]; rfl) h_v382 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v383, s66, hinv66, h_v383⟩ growing hG carrying dropping h_v382 h_v4 he_v383 hinv65 e_v383 s65 v382
    ite_done hinv66 hG with (eo_ite_false_rep _ hx_378 h_v383)
  · ite_branch hbv_378
    ite_stuck hinv64 hG with hx_378

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v496 (n : Nat) (ih : Specs n) (s70 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv70 : s70.Inv) (h64 : Platform64) (hrem : s70.remaining ≤ n) (h_a0 : Represents.rep s70 a0 x_a0) (h_v4 : Represents.rep s70 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_49_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_49_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s70
  rcases Store.boolean_value_term h_a0 with ⟨hx_390, hbv_390⟩ | ⟨hx_390, hbv_390⟩ | ⟨hx_390, hbv_390⟩
  · ite_branch hbv_390
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v390, s71, hinv71, h_v390⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v391, s72, hinv72, h_v391⟩ growing hG carrying h_a0 h_v4 h_v390 dropping
    have h_ite_v440 := (show if_42_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_42_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s72
      rcases Store.boolean_value_term h_a0 with ⟨hx_392, hbv_392⟩ | ⟨hx_392, hbv_392⟩ | ⟨hx_392, hbv_392⟩
      · ite_branch hbv_392
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v392, s73, hinv73, h_v392⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping
        have h_ite_v399 := (show if_37_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v4 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_37_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s73
          rcases Store.boolean_value_term h_a0 with ⟨hx_393, hbv_393⟩ | ⟨hx_393, hbv_393⟩ | ⟨hx_393, hbv_393⟩
          · ite_branch hbv_393
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v393, s74, hinv74, h_v393⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v394, s75, hinv75, h_v394⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 h_v393 dropping
            step as ⟨e_v395, he_v395⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v395 (by rw [he_v395]; rfl) h_v394 h_v4 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v395, s76, hinv76, h_v395⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 h_v393 dropping h_v394 he_v395 e_v395 v394
            step as ⟨e_v396, he_v396⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v396 (by rw [he_v396]; rfl) h_v393 h_v395 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v396, s77, hinv77, h_v396⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 dropping h_v393 h_v395 he_v396 e_v396 v393 v395
            ite_done hinv77 hG with (eo_ite_true_rep _ hx_393 h_v396)
          · ite_branch hbv_393
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v397, s74, hinv74, h_v397⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 dropping
            step as ⟨e_v398, he_v398⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v398 (by rw [he_v398]; rfl) h_v397 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v398, s75, hinv75, h_v398⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 dropping h_v397 he_v398 e_v398 v397
            ite_done hinv75 hG with (eo_ite_false_rep _ hx_393 h_v398)
          · ite_branch hbv_393
            ite_stuck hinv73 hG with hx_393)
        store_step with h_ite_v399 as ⟨v399, s74, hinv74, h_v399⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 dropping h_ite_v399
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s74 0#u32 (0) (by scalar_tac) hinv74 h64 as ⟨v400, s75, hinv75, h_v400⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v392 h_v399 dropping
        step as ⟨e_v401, he_v401⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v401 (by rw [he_v401]; rfl) h_v392 h_v399 h_v400 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v401, s76, hinv76, h_v401⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping h_v392 h_v399 h_v400 he_v401 e_v401 v392 v399 v400
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s76 0#u32 (0) (by scalar_tac) hinv76 h64 as ⟨v402, s77, hinv77, h_v402⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v403, s78, hinv78, h_v403⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 dropping
        have h_ite_v410 := (show if_38_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 v4 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_38_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s78
          rcases Store.boolean_value_term h_a0 with ⟨hx_404, hbv_404⟩ | ⟨hx_404, hbv_404⟩ | ⟨hx_404, hbv_404⟩
          · ite_branch hbv_404
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v404, s79, hinv79, h_v404⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v405, s80, hinv80, h_v405⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 h_v404 dropping
            step as ⟨e_v406, he_v406⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v406 (by rw [he_v406]; rfl) h_v405 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v406, s81, hinv81, h_v406⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 h_v404 dropping h_v405 he_v406 e_v406 v405
            step as ⟨e_v407, he_v407⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s81 e_v407 (by rw [he_v407]; rfl) h_v404 h_v406 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v407, s82, hinv82, h_v407⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 dropping h_v404 h_v406 he_v407 e_v407 v404 v406
            ite_done hinv82 hG with (eo_ite_true_rep _ hx_404 h_v407)
          · ite_branch hbv_404
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v408, s79, hinv79, h_v408⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 dropping
            step as ⟨e_v409, he_v409⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v409 (by rw [he_v409]; rfl) h_v408 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v409, s80, hinv80, h_v409⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 dropping h_v408 he_v409 e_v409 v408
            ite_done hinv80 hG with (eo_ite_false_rep _ hx_404 h_v409)
          · ite_branch hbv_404
            ite_stuck hinv78 hG with hx_404)
        store_step with h_ite_v410 as ⟨v410, s79, hinv79, h_v410⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 dropping h_ite_v410
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by scalar_tac) hinv79 h64 as ⟨v411, s80, hinv80, h_v411⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v403 h_v410 dropping
        step as ⟨e_v412, he_v412⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s80 e_v412 (by rw [he_v412]; rfl) h_v403 h_v410 h_v411 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v412, s81, hinv81, h_v412⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 dropping h_v403 h_v410 h_v411 he_v412 e_v412 v403 v410 v411
        step as ⟨e_v413, he_v413⟩
        store_step with Store.builtin_spec_len s81 e_v413 (by rw [he_v413]; rfl) h_v412 hinv81 h64 as ⟨v413, s82, hinv82, h_v413⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 dropping h_v412 he_v413 e_v413 v412
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s82 2#u32 (-2) (by scalar_tac) hinv82 h64 as ⟨v414, s83, hinv83, h_v414⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 h_v413 dropping
        step as ⟨e_v415, he_v415⟩
        store_step with Store.builtin_spec_add s83 e_v415 (by rw [he_v415]; rfl) h_v413 h_v414 hinv83 h64 as ⟨v415, s84, hinv84, h_v415⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v401 h_v402 dropping h_v413 h_v414 he_v415 e_v415 v413 v414
        step as ⟨e_v416, he_v416⟩
        store_step with Store.builtin_spec_extract s84 e_v416 (by rw [he_v416]; rfl) h_v401 h_v402 h_v415 hinv84 h64 as ⟨v416, s85, hinv85, h_v416⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping h_v401 h_v402 h_v415 he_v416 e_v416 v401 v402 v415
        ite_done hinv85 hG with (eo_ite_true_rep _ hx_392 h_v416)
      · ite_branch hbv_392
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v417, s73, hinv73, h_v417⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping
        have h_ite_v424 := (show if_39_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v4 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_39_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s73
          rcases Store.boolean_value_term h_a0 with ⟨hx_418, hbv_418⟩ | ⟨hx_418, hbv_418⟩ | ⟨hx_418, hbv_418⟩
          · ite_branch hbv_418
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v418, s74, hinv74, h_v418⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v419, s75, hinv75, h_v419⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 h_v418 dropping
            step as ⟨e_v420, he_v420⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v420 (by rw [he_v420]; rfl) h_v419 h_v4 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v420, s76, hinv76, h_v420⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 h_v418 dropping h_v419 he_v420 e_v420 v419
            step as ⟨e_v421, he_v421⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v421 (by rw [he_v421]; rfl) h_v418 h_v420 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v421, s77, hinv77, h_v421⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 dropping h_v418 h_v420 he_v421 e_v421 v418 v420
            ite_done hinv77 hG with (eo_ite_true_rep _ hx_418 h_v421)
          · ite_branch hbv_418
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v422, s74, hinv74, h_v422⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 dropping
            step as ⟨e_v423, he_v423⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v423 (by rw [he_v423]; rfl) h_v422 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v423, s75, hinv75, h_v423⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 dropping h_v422 he_v423 e_v423 v422
            ite_done hinv75 hG with (eo_ite_false_rep _ hx_418 h_v423)
          · ite_branch hbv_418
            ite_stuck hinv73 hG with hx_418)
        store_step with h_ite_v424 as ⟨v424, s74, hinv74, h_v424⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 dropping h_ite_v424
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s74 0#u32 (0) (by scalar_tac) hinv74 h64 as ⟨v425, s75, hinv75, h_v425⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v417 h_v424 dropping
        step as ⟨e_v426, he_v426⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v426 (by rw [he_v426]; rfl) h_v417 h_v424 h_v425 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v426, s76, hinv76, h_v426⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping h_v417 h_v424 h_v425 he_v426 e_v426 v417 v424 v425
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s76 1#u32 (1) (by scalar_tac) hinv76 h64 as ⟨v427, s77, hinv77, h_v427⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v428, s78, hinv78, h_v428⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 dropping
        have h_ite_v435 := (show if_40_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 v4 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_40_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s78
          rcases Store.boolean_value_term h_a0 with ⟨hx_429, hbv_429⟩ | ⟨hx_429, hbv_429⟩ | ⟨hx_429, hbv_429⟩
          · ite_branch hbv_429
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v429, s79, hinv79, h_v429⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v430, s80, hinv80, h_v430⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 h_v429 dropping
            step as ⟨e_v431, he_v431⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v431 (by rw [he_v431]; rfl) h_v430 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v431, s81, hinv81, h_v431⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 h_v429 dropping h_v430 he_v431 e_v431 v430
            step as ⟨e_v432, he_v432⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s81 e_v432 (by rw [he_v432]; rfl) h_v429 h_v431 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v432, s82, hinv82, h_v432⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 dropping h_v429 h_v431 he_v432 e_v432 v429 v431
            ite_done hinv82 hG with (eo_ite_true_rep _ hx_429 h_v432)
          · ite_branch hbv_429
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v433, s79, hinv79, h_v433⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 dropping
            step as ⟨e_v434, he_v434⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v434 (by rw [he_v434]; rfl) h_v433 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v434, s80, hinv80, h_v434⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 dropping h_v433 he_v434 e_v434 v433
            ite_done hinv80 hG with (eo_ite_false_rep _ hx_429 h_v434)
          · ite_branch hbv_429
            ite_stuck hinv78 hG with hx_429)
        store_step with h_ite_v435 as ⟨v435, s79, hinv79, h_v435⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 dropping h_ite_v435
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by scalar_tac) hinv79 h64 as ⟨v436, s80, hinv80, h_v436⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 h_v428 h_v435 dropping
        step as ⟨e_v437, he_v437⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s80 e_v437 (by rw [he_v437]; rfl) h_v428 h_v435 h_v436 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v437, s81, hinv81, h_v437⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 dropping h_v428 h_v435 h_v436 he_v437 e_v437 v428 v435 v436
        step as ⟨e_v438, he_v438⟩
        store_step with Store.builtin_spec_len s81 e_v438 (by rw [he_v438]; rfl) h_v437 hinv81 h64 as ⟨v438, s82, hinv82, h_v438⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 h_v426 h_v427 dropping h_v437 he_v438 e_v438 v437
        step as ⟨e_v439, he_v439⟩
        store_step with Store.builtin_spec_extract s82 e_v439 (by rw [he_v439]; rfl) h_v426 h_v427 h_v438 hinv82 h64 as ⟨v439, s83, hinv83, h_v439⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping h_v426 h_v427 h_v438 he_v439 e_v439 v426 v427 v438
        ite_done hinv83 hG with (eo_ite_false_rep _ hx_392 h_v439)
      · ite_branch hbv_392
        ite_stuck hinv72 hG with hx_392)
    store_step with h_ite_v440 as ⟨v440, s73, hinv73, h_v440⟩ growing hG carrying h_a0 h_v4 h_v390 h_v391 dropping h_ite_v440
    step as ⟨e_v441, he_v441⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v441 (by rw [he_v441]; rfl) h_v391 h_v440 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v441, s74, hinv74, h_v441⟩ growing hG carrying h_a0 h_v4 h_v390 dropping h_v391 h_v440 he_v441 e_v441 v391 v440
    store_step with ih.eo__24str_5fflatten s74 v441 _ hinv74 h64 (hG.rem hrem) h_v441 as ⟨v442, s75, hinv75, h_v442⟩ growing hG carrying h_a0 h_v4 h_v390 dropping h_v441 v441
    step as ⟨e_v443, he_v443⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v443 (by rw [he_v443]; rfl) h_v390 h_v442 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v443, s76, hinv76, h_v443⟩ growing hG carrying h_a0 h_v4 dropping h_v390 h_v442 he_v443 e_v443 v390 v442
    ite_done hinv76 hG with (eo_ite_true_rep _ hx_390 h_v443)
  · ite_branch hbv_390
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v444, s71, hinv71, h_v444⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v493 := (show if_48_eo__24eo_5fprog_5fconcat_5fcprop s71 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s71.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_48_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s71
      rcases Store.boolean_value_term h_a0 with ⟨hx_445, hbv_445⟩ | ⟨hx_445, hbv_445⟩ | ⟨hx_445, hbv_445⟩
      · ite_branch hbv_445
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v445, s72, hinv72, h_v445⟩ growing hG carrying h_a0 h_v4 h_v444 dropping
        have h_ite_v452 := (show if_43_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 v4 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_43_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s72
          rcases Store.boolean_value_term h_a0 with ⟨hx_446, hbv_446⟩ | ⟨hx_446, hbv_446⟩ | ⟨hx_446, hbv_446⟩
          · ite_branch hbv_446
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v446, s73, hinv73, h_v446⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v447, s74, hinv74, h_v447⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 h_v446 dropping
            step as ⟨e_v448, he_v448⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v448 (by rw [he_v448]; rfl) h_v447 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v448, s75, hinv75, h_v448⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 h_v446 dropping h_v447 he_v448 e_v448 v447
            step as ⟨e_v449, he_v449⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v449 (by rw [he_v449]; rfl) h_v446 h_v448 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v449, s76, hinv76, h_v449⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 dropping h_v446 h_v448 he_v449 e_v449 v446 v448
            ite_done hinv76 hG with (eo_ite_true_rep _ hx_446 h_v449)
          · ite_branch hbv_446
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v450, s73, hinv73, h_v450⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 dropping
            step as ⟨e_v451, he_v451⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v451 (by rw [he_v451]; rfl) h_v450 h_v4 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v451, s74, hinv74, h_v451⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 dropping h_v450 he_v451 e_v451 v450
            ite_done hinv74 hG with (eo_ite_false_rep _ hx_446 h_v451)
          · ite_branch hbv_446
            ite_stuck hinv72 hG with hx_446)
        store_step with h_ite_v452 as ⟨v452, s73, hinv73, h_v452⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 dropping h_ite_v452
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s73 0#u32 (0) (by scalar_tac) hinv73 h64 as ⟨v453, s74, hinv74, h_v453⟩ growing hG carrying h_a0 h_v4 h_v444 h_v445 h_v452 dropping
        step as ⟨e_v454, he_v454⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s74 e_v454 (by rw [he_v454]; rfl) h_v445 h_v452 h_v453 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v454, s75, hinv75, h_v454⟩ growing hG carrying h_a0 h_v4 h_v444 dropping h_v445 h_v452 h_v453 he_v454 e_v454 v445 v452 v453
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s75 0#u32 (0) (by scalar_tac) hinv75 h64 as ⟨v455, s76, hinv76, h_v455⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s76 hinv76 h64 as ⟨v456, s77, hinv77, h_v456⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 dropping
        have h_ite_v463 := (show if_44_eo__24eo_5fprog_5fconcat_5fcprop s77 a0 v4 ⦃ r s' => s'.Inv ∧ s77.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_44_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s77
          rcases Store.boolean_value_term h_a0 with ⟨hx_457, hbv_457⟩ | ⟨hx_457, hbv_457⟩ | ⟨hx_457, hbv_457⟩
          · ite_branch hbv_457
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v457, s78, hinv78, h_v457⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v458, s79, hinv79, h_v458⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 h_v457 dropping
            step as ⟨e_v459, he_v459⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v459 (by rw [he_v459]; rfl) h_v458 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v459, s80, hinv80, h_v459⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 h_v457 dropping h_v458 he_v459 e_v459 v458
            step as ⟨e_v460, he_v460⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s80 e_v460 (by rw [he_v460]; rfl) h_v457 h_v459 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v460, s81, hinv81, h_v460⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 dropping h_v457 h_v459 he_v460 e_v460 v457 v459
            ite_done hinv81 hG with (eo_ite_true_rep _ hx_457 h_v460)
          · ite_branch hbv_457
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v461, s78, hinv78, h_v461⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 dropping
            step as ⟨e_v462, he_v462⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s78 e_v462 (by rw [he_v462]; rfl) h_v461 h_v4 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v462, s79, hinv79, h_v462⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 dropping h_v461 he_v462 e_v462 v461
            ite_done hinv79 hG with (eo_ite_false_rep _ hx_457 h_v462)
          · ite_branch hbv_457
            ite_stuck hinv77 hG with hx_457)
        store_step with h_ite_v463 as ⟨v463, s78, hinv78, h_v463⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 dropping h_ite_v463
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s78 0#u32 (0) (by scalar_tac) hinv78 h64 as ⟨v464, s79, hinv79, h_v464⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v456 h_v463 dropping
        step as ⟨e_v465, he_v465⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s79 e_v465 (by rw [he_v465]; rfl) h_v456 h_v463 h_v464 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v465, s80, hinv80, h_v465⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 dropping h_v456 h_v463 h_v464 he_v465 e_v465 v456 v463 v464
        step as ⟨e_v466, he_v466⟩
        store_step with Store.builtin_spec_len s80 e_v466 (by rw [he_v466]; rfl) h_v465 hinv80 h64 as ⟨v466, s81, hinv81, h_v466⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 dropping h_v465 he_v466 e_v466 v465
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s81 2#u32 (-2) (by scalar_tac) hinv81 h64 as ⟨v467, s82, hinv82, h_v467⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 h_v466 dropping
        step as ⟨e_v468, he_v468⟩
        store_step with Store.builtin_spec_add s82 e_v468 (by rw [he_v468]; rfl) h_v466 h_v467 hinv82 h64 as ⟨v468, s83, hinv83, h_v468⟩ growing hG carrying h_a0 h_v4 h_v444 h_v454 h_v455 dropping h_v466 h_v467 he_v468 e_v468 v466 v467
        step as ⟨e_v469, he_v469⟩
        store_step with Store.builtin_spec_extract s83 e_v469 (by rw [he_v469]; rfl) h_v454 h_v455 h_v468 hinv83 h64 as ⟨v469, s84, hinv84, h_v469⟩ growing hG carrying h_a0 h_v4 h_v444 dropping h_v454 h_v455 h_v468 he_v469 hinv83 e_v469 s83 v454 v455 v468
        ite_done hinv84 hG with (eo_ite_true_rep _ hx_445 h_v469)
      · ite_branch hbv_445
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v470, s72, hinv72, h_v470⟩ growing hG carrying h_a0 h_v4 h_v444 dropping
        have h_ite_v477 := (show if_45_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 v4 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_45_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s72
          rcases Store.boolean_value_term h_a0 with ⟨hx_471, hbv_471⟩ | ⟨hx_471, hbv_471⟩ | ⟨hx_471, hbv_471⟩
          · ite_branch hbv_471
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v471, s73, hinv73, h_v471⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v472, s74, hinv74, h_v472⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 h_v471 dropping
            step as ⟨e_v473, he_v473⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v473 (by rw [he_v473]; rfl) h_v472 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v473, s75, hinv75, h_v473⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 h_v471 dropping h_v472 he_v473 e_v473 v472
            step as ⟨e_v474, he_v474⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v474 (by rw [he_v474]; rfl) h_v471 h_v473 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v474, s76, hinv76, h_v474⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 dropping h_v471 h_v473 he_v474 e_v474 v471 v473
            ite_done hinv76 hG with (eo_ite_true_rep _ hx_471 h_v474)
          · ite_branch hbv_471
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v475, s73, hinv73, h_v475⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 dropping
            step as ⟨e_v476, he_v476⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v476 (by rw [he_v476]; rfl) h_v475 h_v4 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v476, s74, hinv74, h_v476⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 dropping h_v475 he_v476 e_v476 v475
            ite_done hinv74 hG with (eo_ite_false_rep _ hx_471 h_v476)
          · ite_branch hbv_471
            ite_stuck hinv72 hG with hx_471)
        store_step with h_ite_v477 as ⟨v477, s73, hinv73, h_v477⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 dropping h_ite_v477
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s73 0#u32 (0) (by scalar_tac) hinv73 h64 as ⟨v478, s74, hinv74, h_v478⟩ growing hG carrying h_a0 h_v4 h_v444 h_v470 h_v477 dropping
        step as ⟨e_v479, he_v479⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s74 e_v479 (by rw [he_v479]; rfl) h_v470 h_v477 h_v478 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v479, s75, hinv75, h_v479⟩ growing hG carrying h_a0 h_v4 h_v444 dropping h_v470 h_v477 h_v478 he_v479 e_v479 v470 v477 v478
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s75 1#u32 (1) (by scalar_tac) hinv75 h64 as ⟨v480, s76, hinv76, h_v480⟩ growing hG carrying h_a0 h_v4 h_v444 h_v479 dropping hinv75 s75
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s76 hinv76 h64 as ⟨v481, s77, hinv77, h_v481⟩ growing hG carrying h_a0 h_v4 h_v444 h_v479 h_v480 dropping hinv76 s76
        have h_ite_v488 := (show if_46_eo__24eo_5fprog_5fconcat_5fcprop s77 a0 v4 ⦃ r s' => s'.Inv ∧ s77.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_46_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s77
          rcases Store.boolean_value_term h_a0 with ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩
          · ite_branch hbv_482
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v482, s78, hinv78, h_v482⟩ growing hG carrying h_v4 h_v444 h_v479 h_v480 h_v481 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v483, s79, hinv79, h_v483⟩ growing hG carrying h_v4 h_v444 h_v479 h_v480 h_v481 h_v482 dropping
            step as ⟨e_v484, he_v484⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v484 (by rw [he_v484]; rfl) h_v483 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v484, s80, hinv80, h_v484⟩ growing hG carrying h_v4 h_v444 h_v479 h_v480 h_v481 h_v482 dropping h_v483 he_v484 e_v484 v483
            step as ⟨e_v485, he_v485⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s80 e_v485 (by rw [he_v485]; rfl) h_v482 h_v484 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v485, s81, hinv81, h_v485⟩ growing hG carrying h_v4 h_v444 h_v479 h_v480 h_v481 dropping h_v482 h_v484 he_v485 e_v485 v482 v484
            ite_done hinv81 hG with (eo_ite_true_rep _ hx_482 h_v485)
          · ite_branch hbv_482
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v486, s78, hinv78, h_v486⟩ growing hG carrying h_v4 h_v444 h_v479 h_v480 h_v481 dropping h_a0
            step as ⟨e_v487, he_v487⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s78 e_v487 (by rw [he_v487]; rfl) h_v486 h_v4 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v487, s79, hinv79, h_v487⟩ growing hG carrying h_v444 h_v479 h_v480 h_v481 dropping h_v4 h_v486 he_v487 e_v487 v4 v486
            ite_done hinv79 hG with (eo_ite_false_rep _ hx_482 h_v487)
          · ite_branch hbv_482
            ite_stuck hinv77 hG with hx_482)
        store_step with h_ite_v488 as ⟨v488, s78, hinv78, h_v488⟩ growing hG carrying h_v444 h_v479 h_v480 h_v481 dropping h_a0 h_ite_v488 hinv77 s77 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s78 0#u32 (0) (by scalar_tac) hinv78 h64 as ⟨v489, s79, hinv79, h_v489⟩ growing hG carrying h_v444 h_v479 h_v480 h_v481 h_v488 dropping hinv78 s78
        step as ⟨e_v490, he_v490⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s79 e_v490 (by rw [he_v490]; rfl) h_v481 h_v488 h_v489 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v490, s80, hinv80, h_v490⟩ growing hG carrying h_v444 h_v479 h_v480 dropping h_v481 h_v488 h_v489 he_v490 hinv79 e_v490 s79 v481 v488 v489
        step as ⟨e_v491, he_v491⟩
        store_step with Store.builtin_spec_len s80 e_v491 (by rw [he_v491]; rfl) h_v490 hinv80 h64 as ⟨v491, s81, hinv81, h_v491⟩ growing hG carrying h_v444 h_v479 h_v480 dropping h_v490 he_v491 hinv80 e_v491 s80 v490
        step as ⟨e_v492, he_v492⟩
        store_step with Store.builtin_spec_extract s81 e_v492 (by rw [he_v492]; rfl) h_v479 h_v480 h_v491 hinv81 h64 as ⟨v492, s82, hinv82, h_v492⟩ growing hG carrying h_v444 dropping h_v479 h_v480 h_v491 he_v492 hinv81 e_v492 s81 v479 v480 v491
        ite_done hinv82 hG with (eo_ite_false_rep _ hx_445 h_v492)
      · ite_branch hbv_445
        ite_stuck hinv71 hG with hx_445)
    store_step with h_ite_v493 as ⟨v493, s72, hinv72, h_v493⟩ growing hG carrying h_v444 dropping h_a0 h_ite_v493 hinv71 s71 v4
    step as ⟨e_v494, he_v494⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v494 (by rw [he_v494]; rfl) h_v444 h_v493 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v494, s73, hinv73, h_v494⟩ growing hG carrying dropping h_v444 h_v493 he_v494 hinv72 e_v494 s72 v444 v493
    store_step with ih.eo__24str_5fflatten s73 v494 _ hinv73 h64 (hG.rem hrem) h_v494 as ⟨v495, s74, hinv74, h_v495⟩ growing hG carrying dropping h_v494 hinv73 s73 v494
    ite_done hinv74 hG with (eo_ite_false_rep _ hx_390 h_v495)
  · ite_branch hbv_390
    ite_stuck hinv70 hG with hx_390

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v525 (n : Nat) (ih : Specs n) (s71 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv71 : s71.Inv) (h64 : Platform64) (hrem : s71.remaining ≤ n) (h_a0 : Represents.rep s71 a0 x_a0) (h_v7 : Represents.rep s71 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_52_eo__24eo_5fprog_5fconcat_5fcprop s71 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s71.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_52_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s71
  rcases Store.boolean_value_term h_a0 with ⟨hx_497, hbv_497⟩ | ⟨hx_497, hbv_497⟩ | ⟨hx_497, hbv_497⟩
  · ite_branch hbv_497
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v497, s72, hinv72, h_v497⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v498, s73, hinv73, h_v498⟩ growing hG carrying h_a0 h_v7 h_v497 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v499, s74, hinv74, h_v499⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 dropping
    have h_ite_v506 := (show if_50_eo__24eo_5fprog_5fconcat_5fcprop s74 a0 v7 ⦃ r s' => s'.Inv ∧ s74.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_50_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s74
      rcases Store.boolean_value_term h_a0 with ⟨hx_500, hbv_500⟩ | ⟨hx_500, hbv_500⟩ | ⟨hx_500, hbv_500⟩
      · ite_branch hbv_500
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v500, s75, hinv75, h_v500⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v501, s76, hinv76, h_v501⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 h_v500 dropping
        step as ⟨e_v502, he_v502⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v502 (by rw [he_v502]; rfl) h_v501 h_v7 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v502, s77, hinv77, h_v502⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 h_v500 dropping h_v501 he_v502 e_v502 v501
        step as ⟨e_v503, he_v503⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s77 e_v503 (by rw [he_v503]; rfl) h_v500 h_v502 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v503, s78, hinv78, h_v503⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 dropping h_v500 h_v502 he_v503 e_v503 v500 v502
        ite_done hinv78 hG with (eo_ite_true_rep _ hx_500 h_v503)
      · ite_branch hbv_500
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v504, s75, hinv75, h_v504⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 dropping
        step as ⟨e_v505, he_v505⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v505 (by rw [he_v505]; rfl) h_v504 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v505, s76, hinv76, h_v505⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 dropping h_v504 he_v505 e_v505 v504
        ite_done hinv76 hG with (eo_ite_false_rep _ hx_500 h_v505)
      · ite_branch hbv_500
        ite_stuck hinv74 hG with hx_500)
    store_step with h_ite_v506 as ⟨v506, s75, hinv75, h_v506⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 dropping h_ite_v506
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s75 1#u32 (1) (by scalar_tac) hinv75 h64 as ⟨v507, s76, hinv76, h_v507⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 h_v499 h_v506 dropping
    step as ⟨e_v508, he_v508⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s76 e_v508 (by rw [he_v508]; rfl) h_v499 h_v506 h_v507 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v508, s77, hinv77, h_v508⟩ growing hG carrying h_a0 h_v7 h_v497 h_v498 dropping h_v499 h_v506 h_v507 he_v508 e_v508 v499 v506 v507
    step as ⟨e_v509, he_v509⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s77 e_v509 (by rw [he_v509]; rfl) h_v498 h_v508 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v509, s78, hinv78, h_v509⟩ growing hG carrying h_a0 h_v7 h_v497 dropping h_v498 h_v508 he_v509 e_v509 v498 v508
    store_step with ih.eo__24str_5fflatten s78 v509 _ hinv78 h64 (hG.rem hrem) h_v509 as ⟨v510, s79, hinv79, h_v510⟩ growing hG carrying h_a0 h_v7 h_v497 dropping h_v509 v509
    step as ⟨e_v511, he_v511⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s79 e_v511 (by rw [he_v511]; rfl) h_v497 h_v510 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v511, s80, hinv80, h_v511⟩ growing hG carrying h_a0 h_v7 dropping h_v497 h_v510 he_v511 hinv79 e_v511 s79 v497 v510
    ite_done hinv80 hG with (eo_ite_true_rep _ hx_497 h_v511)
  · ite_branch hbv_497
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s71 hinv71 h64 as ⟨v512, s72, hinv72, h_v512⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s72 hinv72 h64 as ⟨v513, s73, hinv73, h_v513⟩ growing hG carrying h_a0 h_v7 h_v512 dropping hinv72 s72
    have h_ite_v520 := (show if_51_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v7 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_51_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s73
      rcases Store.boolean_value_term h_a0 with ⟨hx_514, hbv_514⟩ | ⟨hx_514, hbv_514⟩ | ⟨hx_514, hbv_514⟩
      · ite_branch hbv_514
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v514, s74, hinv74, h_v514⟩ growing hG carrying h_v7 h_v512 h_v513 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v515, s75, hinv75, h_v515⟩ growing hG carrying h_v7 h_v512 h_v513 h_v514 dropping
        step as ⟨e_v516, he_v516⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v516 (by rw [he_v516]; rfl) h_v515 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v516, s76, hinv76, h_v516⟩ growing hG carrying h_v7 h_v512 h_v513 h_v514 dropping h_v515 he_v516 e_v516 v515
        step as ⟨e_v517, he_v517⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v517 (by rw [he_v517]; rfl) h_v514 h_v516 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v517, s77, hinv77, h_v517⟩ growing hG carrying h_v7 h_v512 h_v513 dropping h_v514 h_v516 he_v517 e_v517 v514 v516
        ite_done hinv77 hG with (eo_ite_true_rep _ hx_514 h_v517)
      · ite_branch hbv_514
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v518, s74, hinv74, h_v518⟩ growing hG carrying h_v7 h_v512 h_v513 dropping h_a0
        step as ⟨e_v519, he_v519⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v519 (by rw [he_v519]; rfl) h_v518 h_v7 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v519, s75, hinv75, h_v519⟩ growing hG carrying h_v512 h_v513 dropping h_v518 h_v7 he_v519 e_v519 v518 v7
        ite_done hinv75 hG with (eo_ite_false_rep _ hx_514 h_v519)
      · ite_branch hbv_514
        ite_stuck hinv73 hG with hx_514)
    store_step with h_ite_v520 as ⟨v520, s74, hinv74, h_v520⟩ growing hG carrying h_v512 h_v513 dropping h_a0 h_ite_v520 hinv73 s73 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s74 1#u32 (1) (by scalar_tac) hinv74 h64 as ⟨v521, s75, hinv75, h_v521⟩ growing hG carrying h_v512 h_v513 h_v520 dropping hinv74 s74
    step as ⟨e_v522, he_v522⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v522 (by rw [he_v522]; rfl) h_v513 h_v520 h_v521 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v522, s76, hinv76, h_v522⟩ growing hG carrying h_v512 dropping h_v513 h_v520 h_v521 he_v522 hinv75 e_v522 s75 v513 v520 v521
    step as ⟨e_v523, he_v523⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v523 (by rw [he_v523]; rfl) h_v512 h_v522 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v523, s77, hinv77, h_v523⟩ growing hG carrying dropping h_v512 h_v522 he_v523 hinv76 e_v523 s76 v512 v522
    store_step with ih.eo__24str_5fflatten s77 v523 _ hinv77 h64 (hG.rem hrem) h_v523 as ⟨v524, s78, hinv78, h_v524⟩ growing hG carrying dropping h_v523 hinv77 s77 v523
    ite_done hinv78 hG with (eo_ite_false_rep _ hx_497 h_v524)
  · ite_branch hbv_497
    ite_stuck hinv71 hG with hx_497

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v637 (n : Nat) (ih : Specs n) (s77 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv77 : s77.Inv) (h64 : Platform64) (hrem : s77.remaining ≤ n) (h_a0 : Represents.rep s77 a0 x_a0) (h_v4 : Represents.rep s77 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_65_eo__24eo_5fprog_5fconcat_5fcprop s77 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s77.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_65_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s77
  rcases Store.boolean_value_term h_a0 with ⟨hx_531, hbv_531⟩ | ⟨hx_531, hbv_531⟩ | ⟨hx_531, hbv_531⟩
  · ite_branch hbv_531
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v531, s78, hinv78, h_v531⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v532, s79, hinv79, h_v532⟩ growing hG carrying h_a0 h_v4 h_v531 dropping
    have h_ite_v581 := (show if_58_eo__24eo_5fprog_5fconcat_5fcprop s79 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_58_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s79
      rcases Store.boolean_value_term h_a0 with ⟨hx_533, hbv_533⟩ | ⟨hx_533, hbv_533⟩ | ⟨hx_533, hbv_533⟩
      · ite_branch hbv_533
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v533, s80, hinv80, h_v533⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping
        have h_ite_v540 := (show if_53_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v4 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_53_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s80
          rcases Store.boolean_value_term h_a0 with ⟨hx_534, hbv_534⟩ | ⟨hx_534, hbv_534⟩ | ⟨hx_534, hbv_534⟩
          · ite_branch hbv_534
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v534, s81, hinv81, h_v534⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v535, s82, hinv82, h_v535⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 h_v534 dropping
            step as ⟨e_v536, he_v536⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v536 (by rw [he_v536]; rfl) h_v535 h_v4 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v536, s83, hinv83, h_v536⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 h_v534 dropping h_v535 he_v536 e_v536 v535
            step as ⟨e_v537, he_v537⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v537 (by rw [he_v537]; rfl) h_v534 h_v536 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v537, s84, hinv84, h_v537⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 dropping h_v534 h_v536 he_v537 e_v537 v534 v536
            ite_done hinv84 hG with (eo_ite_true_rep _ hx_534 h_v537)
          · ite_branch hbv_534
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v538, s81, hinv81, h_v538⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 dropping
            step as ⟨e_v539, he_v539⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v539 (by rw [he_v539]; rfl) h_v538 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v539, s82, hinv82, h_v539⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 dropping h_v538 he_v539 e_v539 v538
            ite_done hinv82 hG with (eo_ite_false_rep _ hx_534 h_v539)
          · ite_branch hbv_534
            ite_stuck hinv80 hG with hx_534)
        store_step with h_ite_v540 as ⟨v540, s81, hinv81, h_v540⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 dropping h_ite_v540
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s81 0#u32 (0) (by scalar_tac) hinv81 h64 as ⟨v541, s82, hinv82, h_v541⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v533 h_v540 dropping
        step as ⟨e_v542, he_v542⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v542 (by rw [he_v542]; rfl) h_v533 h_v540 h_v541 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v542, s83, hinv83, h_v542⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping h_v533 h_v540 h_v541 he_v542 e_v542 v533 v540 v541
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s83 0#u32 (0) (by scalar_tac) hinv83 h64 as ⟨v543, s84, hinv84, h_v543⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v544, s85, hinv85, h_v544⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 dropping
        have h_ite_v551 := (show if_54_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_54_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s85
          rcases Store.boolean_value_term h_a0 with ⟨hx_545, hbv_545⟩ | ⟨hx_545, hbv_545⟩ | ⟨hx_545, hbv_545⟩
          · ite_branch hbv_545
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v545, s86, hinv86, h_v545⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v546, s87, hinv87, h_v546⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 h_v545 dropping
            step as ⟨e_v547, he_v547⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v547 (by rw [he_v547]; rfl) h_v546 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v547, s88, hinv88, h_v547⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 h_v545 dropping h_v546 he_v547 e_v547 v546
            step as ⟨e_v548, he_v548⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v548 (by rw [he_v548]; rfl) h_v545 h_v547 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v548, s89, hinv89, h_v548⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 dropping h_v545 h_v547 he_v548 e_v548 v545 v547
            ite_done hinv89 hG with (eo_ite_true_rep _ hx_545 h_v548)
          · ite_branch hbv_545
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v549, s86, hinv86, h_v549⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 dropping
            step as ⟨e_v550, he_v550⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v550 (by rw [he_v550]; rfl) h_v549 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v550, s87, hinv87, h_v550⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 dropping h_v549 he_v550 e_v550 v549
            ite_done hinv87 hG with (eo_ite_false_rep _ hx_545 h_v550)
          · ite_branch hbv_545
            ite_stuck hinv85 hG with hx_545)
        store_step with h_ite_v551 as ⟨v551, s86, hinv86, h_v551⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 dropping h_ite_v551
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v552, s87, hinv87, h_v552⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v544 h_v551 dropping
        step as ⟨e_v553, he_v553⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v553 (by rw [he_v553]; rfl) h_v544 h_v551 h_v552 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v553, s88, hinv88, h_v553⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 dropping h_v544 h_v551 h_v552 he_v553 e_v553 v544 v551 v552
        step as ⟨e_v554, he_v554⟩
        store_step with Store.builtin_spec_len s88 e_v554 (by rw [he_v554]; rfl) h_v553 hinv88 h64 as ⟨v554, s89, hinv89, h_v554⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 dropping h_v553 he_v554 e_v554 v553
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s89 2#u32 (-2) (by scalar_tac) hinv89 h64 as ⟨v555, s90, hinv90, h_v555⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 h_v554 dropping
        step as ⟨e_v556, he_v556⟩
        store_step with Store.builtin_spec_add s90 e_v556 (by rw [he_v556]; rfl) h_v554 h_v555 hinv90 h64 as ⟨v556, s91, hinv91, h_v556⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v542 h_v543 dropping h_v554 h_v555 he_v556 e_v556 v554 v555
        step as ⟨e_v557, he_v557⟩
        store_step with Store.builtin_spec_extract s91 e_v557 (by rw [he_v557]; rfl) h_v542 h_v543 h_v556 hinv91 h64 as ⟨v557, s92, hinv92, h_v557⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping h_v542 h_v543 h_v556 he_v557 e_v557 v542 v543 v556
        ite_done hinv92 hG with (eo_ite_true_rep _ hx_533 h_v557)
      · ite_branch hbv_533
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v558, s80, hinv80, h_v558⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping
        have h_ite_v565 := (show if_55_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v4 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_55_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s80
          rcases Store.boolean_value_term h_a0 with ⟨hx_559, hbv_559⟩ | ⟨hx_559, hbv_559⟩ | ⟨hx_559, hbv_559⟩
          · ite_branch hbv_559
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v559, s81, hinv81, h_v559⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v560, s82, hinv82, h_v560⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 h_v559 dropping
            step as ⟨e_v561, he_v561⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v561 (by rw [he_v561]; rfl) h_v560 h_v4 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v561, s83, hinv83, h_v561⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 h_v559 dropping h_v560 he_v561 e_v561 v560
            step as ⟨e_v562, he_v562⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v562 (by rw [he_v562]; rfl) h_v559 h_v561 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v562, s84, hinv84, h_v562⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 dropping h_v559 h_v561 he_v562 e_v562 v559 v561
            ite_done hinv84 hG with (eo_ite_true_rep _ hx_559 h_v562)
          · ite_branch hbv_559
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v563, s81, hinv81, h_v563⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 dropping
            step as ⟨e_v564, he_v564⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v564 (by rw [he_v564]; rfl) h_v563 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v564, s82, hinv82, h_v564⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 dropping h_v563 he_v564 e_v564 v563
            ite_done hinv82 hG with (eo_ite_false_rep _ hx_559 h_v564)
          · ite_branch hbv_559
            ite_stuck hinv80 hG with hx_559)
        store_step with h_ite_v565 as ⟨v565, s81, hinv81, h_v565⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 dropping h_ite_v565
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s81 0#u32 (0) (by scalar_tac) hinv81 h64 as ⟨v566, s82, hinv82, h_v566⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v558 h_v565 dropping
        step as ⟨e_v567, he_v567⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v567 (by rw [he_v567]; rfl) h_v558 h_v565 h_v566 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v567, s83, hinv83, h_v567⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping h_v558 h_v565 h_v566 he_v567 e_v567 v558 v565 v566
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s83 1#u32 (1) (by scalar_tac) hinv83 h64 as ⟨v568, s84, hinv84, h_v568⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v569, s85, hinv85, h_v569⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 dropping
        have h_ite_v576 := (show if_56_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_56_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s85
          rcases Store.boolean_value_term h_a0 with ⟨hx_570, hbv_570⟩ | ⟨hx_570, hbv_570⟩ | ⟨hx_570, hbv_570⟩
          · ite_branch hbv_570
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v570, s86, hinv86, h_v570⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v571, s87, hinv87, h_v571⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 h_v570 dropping
            step as ⟨e_v572, he_v572⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v572 (by rw [he_v572]; rfl) h_v571 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v572, s88, hinv88, h_v572⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 h_v570 dropping h_v571 he_v572 e_v572 v571
            step as ⟨e_v573, he_v573⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v573 (by rw [he_v573]; rfl) h_v570 h_v572 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v573, s89, hinv89, h_v573⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 dropping h_v570 h_v572 he_v573 e_v573 v570 v572
            ite_done hinv89 hG with (eo_ite_true_rep _ hx_570 h_v573)
          · ite_branch hbv_570
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v574, s86, hinv86, h_v574⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 dropping
            step as ⟨e_v575, he_v575⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v575 (by rw [he_v575]; rfl) h_v574 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v575, s87, hinv87, h_v575⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 dropping h_v574 he_v575 e_v575 v574
            ite_done hinv87 hG with (eo_ite_false_rep _ hx_570 h_v575)
          · ite_branch hbv_570
            ite_stuck hinv85 hG with hx_570)
        store_step with h_ite_v576 as ⟨v576, s86, hinv86, h_v576⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 dropping h_ite_v576
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v577, s87, hinv87, h_v577⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 h_v569 h_v576 dropping
        step as ⟨e_v578, he_v578⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v578 (by rw [he_v578]; rfl) h_v569 h_v576 h_v577 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v578, s88, hinv88, h_v578⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 dropping h_v569 h_v576 h_v577 he_v578 e_v578 v569 v576 v577
        step as ⟨e_v579, he_v579⟩
        store_step with Store.builtin_spec_len s88 e_v579 (by rw [he_v579]; rfl) h_v578 hinv88 h64 as ⟨v579, s89, hinv89, h_v579⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 h_v567 h_v568 dropping h_v578 he_v579 e_v579 v578
        step as ⟨e_v580, he_v580⟩
        store_step with Store.builtin_spec_extract s89 e_v580 (by rw [he_v580]; rfl) h_v567 h_v568 h_v579 hinv89 h64 as ⟨v580, s90, hinv90, h_v580⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping h_v567 h_v568 h_v579 he_v580 e_v580 v567 v568 v579
        ite_done hinv90 hG with (eo_ite_false_rep _ hx_533 h_v580)
      · ite_branch hbv_533
        ite_stuck hinv79 hG with hx_533)
    store_step with h_ite_v581 as ⟨v581, s80, hinv80, h_v581⟩ growing hG carrying h_a0 h_v4 h_v531 h_v532 dropping h_ite_v581
    step as ⟨e_v582, he_v582⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v582 (by rw [he_v582]; rfl) h_v532 h_v581 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v582, s81, hinv81, h_v582⟩ growing hG carrying h_a0 h_v4 h_v531 dropping h_v532 h_v581 he_v582 e_v582 v532 v581
    store_step with ih.eo__24str_5fflatten s81 v582 _ hinv81 h64 (hG.rem hrem) h_v582 as ⟨v583, s82, hinv82, h_v583⟩ growing hG carrying h_a0 h_v4 h_v531 dropping h_v582 v582
    step as ⟨e_v584, he_v584⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s82 e_v584 (by rw [he_v584]; rfl) h_v531 h_v583 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v584, s83, hinv83, h_v584⟩ growing hG carrying h_a0 h_v4 dropping h_v531 h_v583 he_v584 e_v584 v531 v583
    ite_done hinv83 hG with (eo_ite_true_rep _ hx_531 h_v584)
  · ite_branch hbv_531
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s77 hinv77 h64 as ⟨v585, s78, hinv78, h_v585⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v634 := (show if_64_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_64_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s78
      rcases Store.boolean_value_term h_a0 with ⟨hx_586, hbv_586⟩ | ⟨hx_586, hbv_586⟩ | ⟨hx_586, hbv_586⟩
      · ite_branch hbv_586
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v586, s79, hinv79, h_v586⟩ growing hG carrying h_a0 h_v4 h_v585 dropping
        have h_ite_v593 := (show if_59_eo__24eo_5fprog_5fconcat_5fcprop s79 a0 v4 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_59_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s79
          rcases Store.boolean_value_term h_a0 with ⟨hx_587, hbv_587⟩ | ⟨hx_587, hbv_587⟩ | ⟨hx_587, hbv_587⟩
          · ite_branch hbv_587
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v587, s80, hinv80, h_v587⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v588, s81, hinv81, h_v588⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 h_v587 dropping
            step as ⟨e_v589, he_v589⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v589 (by rw [he_v589]; rfl) h_v588 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v589, s82, hinv82, h_v589⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 h_v587 dropping h_v588 he_v589 e_v589 v588
            step as ⟨e_v590, he_v590⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s82 e_v590 (by rw [he_v590]; rfl) h_v587 h_v589 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v590, s83, hinv83, h_v590⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 dropping h_v587 h_v589 he_v590 e_v590 v587 v589
            ite_done hinv83 hG with (eo_ite_true_rep _ hx_587 h_v590)
          · ite_branch hbv_587
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v591, s80, hinv80, h_v591⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 dropping
            step as ⟨e_v592, he_v592⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v592 (by rw [he_v592]; rfl) h_v591 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v592, s81, hinv81, h_v592⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 dropping h_v591 he_v592 e_v592 v591
            ite_done hinv81 hG with (eo_ite_false_rep _ hx_587 h_v592)
          · ite_branch hbv_587
            ite_stuck hinv79 hG with hx_587)
        store_step with h_ite_v593 as ⟨v593, s80, hinv80, h_v593⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 dropping h_ite_v593
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s80 0#u32 (0) (by scalar_tac) hinv80 h64 as ⟨v594, s81, hinv81, h_v594⟩ growing hG carrying h_a0 h_v4 h_v585 h_v586 h_v593 dropping
        step as ⟨e_v595, he_v595⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s81 e_v595 (by rw [he_v595]; rfl) h_v586 h_v593 h_v594 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v595, s82, hinv82, h_v595⟩ growing hG carrying h_a0 h_v4 h_v585 dropping h_v586 h_v593 h_v594 he_v595 e_v595 v586 v593 v594
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s82 0#u32 (0) (by scalar_tac) hinv82 h64 as ⟨v596, s83, hinv83, h_v596⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v597, s84, hinv84, h_v597⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 dropping
        have h_ite_v604 := (show if_60_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_60_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s84
          rcases Store.boolean_value_term h_a0 with ⟨hx_598, hbv_598⟩ | ⟨hx_598, hbv_598⟩ | ⟨hx_598, hbv_598⟩
          · ite_branch hbv_598
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v598, s85, hinv85, h_v598⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v599, s86, hinv86, h_v599⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 h_v598 dropping
            step as ⟨e_v600, he_v600⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v600 (by rw [he_v600]; rfl) h_v599 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v600, s87, hinv87, h_v600⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 h_v598 dropping h_v599 he_v600 e_v600 v599
            step as ⟨e_v601, he_v601⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v601 (by rw [he_v601]; rfl) h_v598 h_v600 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v601, s88, hinv88, h_v601⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 dropping h_v598 h_v600 he_v601 e_v601 v598 v600
            ite_done hinv88 hG with (eo_ite_true_rep _ hx_598 h_v601)
          · ite_branch hbv_598
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v602, s85, hinv85, h_v602⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 dropping
            step as ⟨e_v603, he_v603⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v603 (by rw [he_v603]; rfl) h_v602 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v603, s86, hinv86, h_v603⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 dropping h_v602 he_v603 e_v603 v602
            ite_done hinv86 hG with (eo_ite_false_rep _ hx_598 h_v603)
          · ite_branch hbv_598
            ite_stuck hinv84 hG with hx_598)
        store_step with h_ite_v604 as ⟨v604, s85, hinv85, h_v604⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 dropping h_ite_v604
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v605, s86, hinv86, h_v605⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v597 h_v604 dropping
        step as ⟨e_v606, he_v606⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v606 (by rw [he_v606]; rfl) h_v597 h_v604 h_v605 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v606, s87, hinv87, h_v606⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 dropping h_v597 h_v604 h_v605 he_v606 e_v606 v597 v604 v605
        step as ⟨e_v607, he_v607⟩
        store_step with Store.builtin_spec_len s87 e_v607 (by rw [he_v607]; rfl) h_v606 hinv87 h64 as ⟨v607, s88, hinv88, h_v607⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 dropping h_v606 he_v607 e_v607 v606
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s88 2#u32 (-2) (by scalar_tac) hinv88 h64 as ⟨v608, s89, hinv89, h_v608⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 h_v607 dropping
        step as ⟨e_v609, he_v609⟩
        store_step with Store.builtin_spec_add s89 e_v609 (by rw [he_v609]; rfl) h_v607 h_v608 hinv89 h64 as ⟨v609, s90, hinv90, h_v609⟩ growing hG carrying h_a0 h_v4 h_v585 h_v595 h_v596 dropping h_v607 h_v608 he_v609 e_v609 v607 v608
        step as ⟨e_v610, he_v610⟩
        store_step with Store.builtin_spec_extract s90 e_v610 (by rw [he_v610]; rfl) h_v595 h_v596 h_v609 hinv90 h64 as ⟨v610, s91, hinv91, h_v610⟩ growing hG carrying h_a0 h_v4 h_v585 dropping h_v595 h_v596 h_v609 he_v610 hinv90 e_v610 s90 v595 v596 v609
        ite_done hinv91 hG with (eo_ite_true_rep _ hx_586 h_v610)
      · ite_branch hbv_586
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v611, s79, hinv79, h_v611⟩ growing hG carrying h_a0 h_v4 h_v585 dropping
        have h_ite_v618 := (show if_61_eo__24eo_5fprog_5fconcat_5fcprop s79 a0 v4 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_61_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s79
          rcases Store.boolean_value_term h_a0 with ⟨hx_612, hbv_612⟩ | ⟨hx_612, hbv_612⟩ | ⟨hx_612, hbv_612⟩
          · ite_branch hbv_612
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v612, s80, hinv80, h_v612⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v613, s81, hinv81, h_v613⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 h_v612 dropping
            step as ⟨e_v614, he_v614⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v614 (by rw [he_v614]; rfl) h_v613 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v614, s82, hinv82, h_v614⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 h_v612 dropping h_v613 he_v614 e_v614 v613
            step as ⟨e_v615, he_v615⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s82 e_v615 (by rw [he_v615]; rfl) h_v612 h_v614 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v615, s83, hinv83, h_v615⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 dropping h_v612 h_v614 he_v615 e_v615 v612 v614
            ite_done hinv83 hG with (eo_ite_true_rep _ hx_612 h_v615)
          · ite_branch hbv_612
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v616, s80, hinv80, h_v616⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 dropping
            step as ⟨e_v617, he_v617⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v617 (by rw [he_v617]; rfl) h_v616 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v617, s81, hinv81, h_v617⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 dropping h_v616 he_v617 e_v617 v616
            ite_done hinv81 hG with (eo_ite_false_rep _ hx_612 h_v617)
          · ite_branch hbv_612
            ite_stuck hinv79 hG with hx_612)
        store_step with h_ite_v618 as ⟨v618, s80, hinv80, h_v618⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 dropping h_ite_v618
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s80 0#u32 (0) (by scalar_tac) hinv80 h64 as ⟨v619, s81, hinv81, h_v619⟩ growing hG carrying h_a0 h_v4 h_v585 h_v611 h_v618 dropping
        step as ⟨e_v620, he_v620⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s81 e_v620 (by rw [he_v620]; rfl) h_v611 h_v618 h_v619 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v620, s82, hinv82, h_v620⟩ growing hG carrying h_a0 h_v4 h_v585 dropping h_v611 h_v618 h_v619 he_v620 e_v620 v611 v618 v619
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s82 1#u32 (1) (by scalar_tac) hinv82 h64 as ⟨v621, s83, hinv83, h_v621⟩ growing hG carrying h_a0 h_v4 h_v585 h_v620 dropping hinv82 s82
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v622, s84, hinv84, h_v622⟩ growing hG carrying h_a0 h_v4 h_v585 h_v620 h_v621 dropping hinv83 s83
        have h_ite_v629 := (show if_62_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_62_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s84
          rcases Store.boolean_value_term h_a0 with ⟨hx_623, hbv_623⟩ | ⟨hx_623, hbv_623⟩ | ⟨hx_623, hbv_623⟩
          · ite_branch hbv_623
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v623, s85, hinv85, h_v623⟩ growing hG carrying h_v4 h_v585 h_v620 h_v621 h_v622 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v624, s86, hinv86, h_v624⟩ growing hG carrying h_v4 h_v585 h_v620 h_v621 h_v622 h_v623 dropping
            step as ⟨e_v625, he_v625⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v625 (by rw [he_v625]; rfl) h_v624 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v625, s87, hinv87, h_v625⟩ growing hG carrying h_v4 h_v585 h_v620 h_v621 h_v622 h_v623 dropping h_v624 he_v625 e_v625 v624
            step as ⟨e_v626, he_v626⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v626 (by rw [he_v626]; rfl) h_v623 h_v625 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v626, s88, hinv88, h_v626⟩ growing hG carrying h_v4 h_v585 h_v620 h_v621 h_v622 dropping h_v623 h_v625 he_v626 e_v626 v623 v625
            ite_done hinv88 hG with (eo_ite_true_rep _ hx_623 h_v626)
          · ite_branch hbv_623
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v627, s85, hinv85, h_v627⟩ growing hG carrying h_v4 h_v585 h_v620 h_v621 h_v622 dropping h_a0
            step as ⟨e_v628, he_v628⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v628 (by rw [he_v628]; rfl) h_v627 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v628, s86, hinv86, h_v628⟩ growing hG carrying h_v585 h_v620 h_v621 h_v622 dropping h_v4 h_v627 he_v628 e_v628 v4 v627
            ite_done hinv86 hG with (eo_ite_false_rep _ hx_623 h_v628)
          · ite_branch hbv_623
            ite_stuck hinv84 hG with hx_623)
        store_step with h_ite_v629 as ⟨v629, s85, hinv85, h_v629⟩ growing hG carrying h_v585 h_v620 h_v621 h_v622 dropping h_a0 h_ite_v629 hinv84 s84 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v630, s86, hinv86, h_v630⟩ growing hG carrying h_v585 h_v620 h_v621 h_v622 h_v629 dropping hinv85 s85
        step as ⟨e_v631, he_v631⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v631 (by rw [he_v631]; rfl) h_v622 h_v629 h_v630 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v631, s87, hinv87, h_v631⟩ growing hG carrying h_v585 h_v620 h_v621 dropping h_v622 h_v629 h_v630 he_v631 hinv86 e_v631 s86 v622 v629 v630
        step as ⟨e_v632, he_v632⟩
        store_step with Store.builtin_spec_len s87 e_v632 (by rw [he_v632]; rfl) h_v631 hinv87 h64 as ⟨v632, s88, hinv88, h_v632⟩ growing hG carrying h_v585 h_v620 h_v621 dropping h_v631 he_v632 hinv87 e_v632 s87 v631
        step as ⟨e_v633, he_v633⟩
        store_step with Store.builtin_spec_extract s88 e_v633 (by rw [he_v633]; rfl) h_v620 h_v621 h_v632 hinv88 h64 as ⟨v633, s89, hinv89, h_v633⟩ growing hG carrying h_v585 dropping h_v620 h_v621 h_v632 he_v633 hinv88 e_v633 s88 v620 v621 v632
        ite_done hinv89 hG with (eo_ite_false_rep _ hx_586 h_v633)
      · ite_branch hbv_586
        ite_stuck hinv78 hG with hx_586)
    store_step with h_ite_v634 as ⟨v634, s79, hinv79, h_v634⟩ growing hG carrying h_v585 dropping h_a0 h_ite_v634 hinv78 s78 v4
    step as ⟨e_v635, he_v635⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v635 (by rw [he_v635]; rfl) h_v585 h_v634 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v635, s80, hinv80, h_v635⟩ growing hG carrying dropping h_v585 h_v634 he_v635 hinv79 e_v635 s79 v585 v634
    store_step with ih.eo__24str_5fflatten s80 v635 _ hinv80 h64 (hG.rem hrem) h_v635 as ⟨v636, s81, hinv81, h_v636⟩ growing hG carrying dropping h_v635 hinv80 s80 v635
    ite_done hinv81 hG with (eo_ite_false_rep _ hx_531 h_v636)
  · ite_branch hbv_531
    ite_stuck hinv77 hG with hx_531

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v666 (n : Nat) (ih : Specs n) (s78 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv78 : s78.Inv) (h64 : Platform64) (hrem : s78.remaining ≤ n) (h_a0 : Represents.rep s78 a0 x_a0) (h_v7 : Represents.rep s78 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_68_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_68_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s78
  rcases Store.boolean_value_term h_a0 with ⟨hx_638, hbv_638⟩ | ⟨hx_638, hbv_638⟩ | ⟨hx_638, hbv_638⟩
  · ite_branch hbv_638
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v638, s79, hinv79, h_v638⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v639, s80, hinv80, h_v639⟩ growing hG carrying h_a0 h_v7 h_v638 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v640, s81, hinv81, h_v640⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 dropping
    have h_ite_v647 := (show if_66_eo__24eo_5fprog_5fconcat_5fcprop s81 a0 v7 ⦃ r s' => s'.Inv ∧ s81.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_66_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s81
      rcases Store.boolean_value_term h_a0 with ⟨hx_641, hbv_641⟩ | ⟨hx_641, hbv_641⟩ | ⟨hx_641, hbv_641⟩
      · ite_branch hbv_641
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v641, s82, hinv82, h_v641⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v642, s83, hinv83, h_v642⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 h_v641 dropping
        step as ⟨e_v643, he_v643⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v643 (by rw [he_v643]; rfl) h_v642 h_v7 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v643, s84, hinv84, h_v643⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 h_v641 dropping h_v642 he_v643 e_v643 v642
        step as ⟨e_v644, he_v644⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s84 e_v644 (by rw [he_v644]; rfl) h_v641 h_v643 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v644, s85, hinv85, h_v644⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 dropping h_v641 h_v643 he_v644 e_v644 v641 v643
        ite_done hinv85 hG with (eo_ite_true_rep _ hx_641 h_v644)
      · ite_branch hbv_641
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v645, s82, hinv82, h_v645⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 dropping
        step as ⟨e_v646, he_v646⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v646 (by rw [he_v646]; rfl) h_v645 h_v7 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v646, s83, hinv83, h_v646⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 dropping h_v645 he_v646 e_v646 v645
        ite_done hinv83 hG with (eo_ite_false_rep _ hx_641 h_v646)
      · ite_branch hbv_641
        ite_stuck hinv81 hG with hx_641)
    store_step with h_ite_v647 as ⟨v647, s82, hinv82, h_v647⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 dropping h_ite_v647
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s82 1#u32 (1) (by scalar_tac) hinv82 h64 as ⟨v648, s83, hinv83, h_v648⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 h_v640 h_v647 dropping
    step as ⟨e_v649, he_v649⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s83 e_v649 (by rw [he_v649]; rfl) h_v640 h_v647 h_v648 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v649, s84, hinv84, h_v649⟩ growing hG carrying h_a0 h_v7 h_v638 h_v639 dropping h_v640 h_v647 h_v648 he_v649 e_v649 v640 v647 v648
    step as ⟨e_v650, he_v650⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v650 (by rw [he_v650]; rfl) h_v639 h_v649 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v650, s85, hinv85, h_v650⟩ growing hG carrying h_a0 h_v7 h_v638 dropping h_v639 h_v649 he_v650 e_v650 v639 v649
    store_step with ih.eo__24str_5fflatten s85 v650 _ hinv85 h64 (hG.rem hrem) h_v650 as ⟨v651, s86, hinv86, h_v651⟩ growing hG carrying h_a0 h_v7 h_v638 dropping h_v650 v650
    step as ⟨e_v652, he_v652⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s86 e_v652 (by rw [he_v652]; rfl) h_v638 h_v651 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v652, s87, hinv87, h_v652⟩ growing hG carrying h_a0 h_v7 dropping h_v638 h_v651 he_v652 hinv86 e_v652 s86 v638 v651
    ite_done hinv87 hG with (eo_ite_true_rep _ hx_638 h_v652)
  · ite_branch hbv_638
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s78 hinv78 h64 as ⟨v653, s79, hinv79, h_v653⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v654, s80, hinv80, h_v654⟩ growing hG carrying h_a0 h_v7 h_v653 dropping hinv79 s79
    have h_ite_v661 := (show if_67_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v7 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_67_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s80
      rcases Store.boolean_value_term h_a0 with ⟨hx_655, hbv_655⟩ | ⟨hx_655, hbv_655⟩ | ⟨hx_655, hbv_655⟩
      · ite_branch hbv_655
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v655, s81, hinv81, h_v655⟩ growing hG carrying h_v7 h_v653 h_v654 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v656, s82, hinv82, h_v656⟩ growing hG carrying h_v7 h_v653 h_v654 h_v655 dropping
        step as ⟨e_v657, he_v657⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v657 (by rw [he_v657]; rfl) h_v656 h_v7 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v657, s83, hinv83, h_v657⟩ growing hG carrying h_v7 h_v653 h_v654 h_v655 dropping h_v656 he_v657 e_v657 v656
        step as ⟨e_v658, he_v658⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v658 (by rw [he_v658]; rfl) h_v655 h_v657 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v658, s84, hinv84, h_v658⟩ growing hG carrying h_v7 h_v653 h_v654 dropping h_v655 h_v657 he_v658 e_v658 v655 v657
        ite_done hinv84 hG with (eo_ite_true_rep _ hx_655 h_v658)
      · ite_branch hbv_655
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v659, s81, hinv81, h_v659⟩ growing hG carrying h_v7 h_v653 h_v654 dropping h_a0
        step as ⟨e_v660, he_v660⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v660 (by rw [he_v660]; rfl) h_v659 h_v7 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v660, s82, hinv82, h_v660⟩ growing hG carrying h_v653 h_v654 dropping h_v659 h_v7 he_v660 e_v660 v659 v7
        ite_done hinv82 hG with (eo_ite_false_rep _ hx_655 h_v660)
      · ite_branch hbv_655
        ite_stuck hinv80 hG with hx_655)
    store_step with h_ite_v661 as ⟨v661, s81, hinv81, h_v661⟩ growing hG carrying h_v653 h_v654 dropping h_a0 h_ite_v661 hinv80 s80 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s81 1#u32 (1) (by scalar_tac) hinv81 h64 as ⟨v662, s82, hinv82, h_v662⟩ growing hG carrying h_v653 h_v654 h_v661 dropping hinv81 s81
    step as ⟨e_v663, he_v663⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v663 (by rw [he_v663]; rfl) h_v654 h_v661 h_v662 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v663, s83, hinv83, h_v663⟩ growing hG carrying h_v653 dropping h_v654 h_v661 h_v662 he_v663 hinv82 e_v663 s82 v654 v661 v662
    step as ⟨e_v664, he_v664⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v664 (by rw [he_v664]; rfl) h_v653 h_v663 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v664, s84, hinv84, h_v664⟩ growing hG carrying dropping h_v653 h_v663 he_v664 hinv83 e_v664 s83 v653 v663
    store_step with ih.eo__24str_5fflatten s84 v664 _ hinv84 h64 (hG.rem hrem) h_v664 as ⟨v665, s85, hinv85, h_v665⟩ growing hG carrying dropping h_v664 hinv84 s84 v664
    ite_done hinv85 hG with (eo_ite_false_rep _ hx_638 h_v665)
  · ite_branch hbv_638
    ite_stuck hinv78 hG with hx_638

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v690 (n : Nat) (ih : Specs n) (s96 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv96 : s96.Inv) (h64 : Platform64) (hrem : s96.remaining ≤ n) (h_a0 : Represents.rep s96 a0 x_a0) (h_v4 : Represents.rep s96 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_69_eo__24eo_5fprog_5fconcat_5fcprop s96 a0 v4 ⦃ r s' => s'.Inv ∧ s96.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_69_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s96
  rcases Store.boolean_value_term h_a0 with ⟨hx_684, hbv_684⟩ | ⟨hx_684, hbv_684⟩ | ⟨hx_684, hbv_684⟩
  · ite_branch hbv_684
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s96 hinv96 h64 as ⟨v684, s97, hinv97, h_v684⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v685, s98, hinv98, h_v685⟩ growing hG carrying h_v4 h_v684 dropping
    step as ⟨e_v686, he_v686⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s98 e_v686 (by rw [he_v686]; rfl) h_v685 h_v4 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v686, s99, hinv99, h_v686⟩ growing hG carrying h_v4 h_v684 dropping h_v685 he_v686 e_v686 v685
    step as ⟨e_v687, he_v687⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s99 e_v687 (by rw [he_v687]; rfl) h_v684 h_v686 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v687, s100, hinv100, h_v687⟩ growing hG carrying h_v4 dropping h_v684 h_v686 he_v687 hinv99 e_v687 s99 v684 v686
    ite_done hinv100 hG with (eo_ite_true_rep _ hx_684 h_v687)
  · ite_branch hbv_684
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s96 hinv96 h64 as ⟨v688, s97, hinv97, h_v688⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v689, he_v689⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s97 e_v689 (by rw [he_v689]; rfl) h_v688 h_v4 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v689, s98, hinv98, h_v689⟩ growing hG carrying dropping h_v4 h_v688 he_v689 hinv97 e_v689 s97 v688
    ite_done hinv98 hG with (eo_ite_false_rep _ hx_684 h_v689)
  · ite_branch hbv_684
    ite_stuck hinv96 hG with hx_684

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v703 (n : Nat) (ih : Specs n) (s103 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv103 : s103.Inv) (h64 : Platform64) (hrem : s103.remaining ≤ n) (h_a0 : Represents.rep s103 a0 x_a0) (h_v4 : Represents.rep s103 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_70_eo__24eo_5fprog_5fconcat_5fcprop s103 a0 v4 ⦃ r s' => s'.Inv ∧ s103.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_70_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s103
  rcases Store.boolean_value_term h_a0 with ⟨hx_697, hbv_697⟩ | ⟨hx_697, hbv_697⟩ | ⟨hx_697, hbv_697⟩
  · ite_branch hbv_697
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s103 hinv103 h64 as ⟨v697, s104, hinv104, h_v697⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s104 hinv104 h64 as ⟨v698, s105, hinv105, h_v698⟩ growing hG carrying h_v4 h_v697 dropping
    step as ⟨e_v699, he_v699⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s105 e_v699 (by rw [he_v699]; rfl) h_v698 h_v4 hinv105 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v699, s106, hinv106, h_v699⟩ growing hG carrying h_v4 h_v697 dropping h_v698 he_v699 e_v699 v698
    step as ⟨e_v700, he_v700⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s106 e_v700 (by rw [he_v700]; rfl) h_v697 h_v699 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v700, s107, hinv107, h_v700⟩ growing hG carrying h_v4 dropping h_v697 h_v699 he_v700 hinv106 e_v700 s106 v697 v699
    ite_done hinv107 hG with (eo_ite_true_rep _ hx_697 h_v700)
  · ite_branch hbv_697
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s103 hinv103 h64 as ⟨v701, s104, hinv104, h_v701⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v702, he_v702⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s104 e_v702 (by rw [he_v702]; rfl) h_v701 h_v4 hinv104 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v702, s105, hinv105, h_v702⟩ growing hG carrying dropping h_v4 h_v701 he_v702 hinv104 e_v702 s104 v701
    ite_done hinv105 hG with (eo_ite_false_rep _ hx_697 h_v702)
  · ite_branch hbv_697
    ite_stuck hinv103 hG with hx_697

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v815 (n : Nat) (ih : Specs n) (s109 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv109 : s109.Inv) (h64 : Platform64) (hrem : s109.remaining ≤ n) (h_a0 : Represents.rep s109 a0 x_a0) (h_v4 : Represents.rep s109 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_83_eo__24eo_5fprog_5fconcat_5fcprop s109 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s109.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_83_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s109
  rcases Store.boolean_value_term h_a0 with ⟨hx_709, hbv_709⟩ | ⟨hx_709, hbv_709⟩ | ⟨hx_709, hbv_709⟩
  · ite_branch hbv_709
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s109 hinv109 h64 as ⟨v709, s110, hinv110, h_v709⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v710, s111, hinv111, h_v710⟩ growing hG carrying h_a0 h_v4 h_v709 dropping
    have h_ite_v759 := (show if_76_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_76_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s111
      rcases Store.boolean_value_term h_a0 with ⟨hx_711, hbv_711⟩ | ⟨hx_711, hbv_711⟩ | ⟨hx_711, hbv_711⟩
      · ite_branch hbv_711
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v711, s112, hinv112, h_v711⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping
        have h_ite_v718 := (show if_71_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v4 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_71_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s112
          rcases Store.boolean_value_term h_a0 with ⟨hx_712, hbv_712⟩ | ⟨hx_712, hbv_712⟩ | ⟨hx_712, hbv_712⟩
          · ite_branch hbv_712
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v712, s113, hinv113, h_v712⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v713, s114, hinv114, h_v713⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 h_v712 dropping
            step as ⟨e_v714, he_v714⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v714 (by rw [he_v714]; rfl) h_v713 h_v4 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v714, s115, hinv115, h_v714⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 h_v712 dropping h_v713 he_v714 e_v714 v713
            step as ⟨e_v715, he_v715⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v715 (by rw [he_v715]; rfl) h_v712 h_v714 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v715, s116, hinv116, h_v715⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 dropping h_v712 h_v714 he_v715 e_v715 v712 v714
            ite_done hinv116 hG with (eo_ite_true_rep _ hx_712 h_v715)
          · ite_branch hbv_712
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v716, s113, hinv113, h_v716⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 dropping
            step as ⟨e_v717, he_v717⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v717 (by rw [he_v717]; rfl) h_v716 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v717, s114, hinv114, h_v717⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 dropping h_v716 he_v717 e_v717 v716
            ite_done hinv114 hG with (eo_ite_false_rep _ hx_712 h_v717)
          · ite_branch hbv_712
            ite_stuck hinv112 hG with hx_712)
        store_step with h_ite_v718 as ⟨v718, s113, hinv113, h_v718⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 dropping h_ite_v718
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s113 0#u32 (0) (by scalar_tac) hinv113 h64 as ⟨v719, s114, hinv114, h_v719⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v711 h_v718 dropping
        step as ⟨e_v720, he_v720⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v720 (by rw [he_v720]; rfl) h_v711 h_v718 h_v719 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v720, s115, hinv115, h_v720⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping h_v711 h_v718 h_v719 he_v720 e_v720 v711 v718 v719
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s115 0#u32 (0) (by scalar_tac) hinv115 h64 as ⟨v721, s116, hinv116, h_v721⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v722, s117, hinv117, h_v722⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 dropping
        have h_ite_v729 := (show if_72_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 v4 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_72_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s117
          rcases Store.boolean_value_term h_a0 with ⟨hx_723, hbv_723⟩ | ⟨hx_723, hbv_723⟩ | ⟨hx_723, hbv_723⟩
          · ite_branch hbv_723
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v723, s118, hinv118, h_v723⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v724, s119, hinv119, h_v724⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 h_v723 dropping
            step as ⟨e_v725, he_v725⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v725 (by rw [he_v725]; rfl) h_v724 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v725, s120, hinv120, h_v725⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 h_v723 dropping h_v724 he_v725 e_v725 v724
            step as ⟨e_v726, he_v726⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v726 (by rw [he_v726]; rfl) h_v723 h_v725 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v726, s121, hinv121, h_v726⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 dropping h_v723 h_v725 he_v726 e_v726 v723 v725
            ite_done hinv121 hG with (eo_ite_true_rep _ hx_723 h_v726)
          · ite_branch hbv_723
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v727, s118, hinv118, h_v727⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 dropping
            step as ⟨e_v728, he_v728⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v728 (by rw [he_v728]; rfl) h_v727 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v728, s119, hinv119, h_v728⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 dropping h_v727 he_v728 e_v728 v727
            ite_done hinv119 hG with (eo_ite_false_rep _ hx_723 h_v728)
          · ite_branch hbv_723
            ite_stuck hinv117 hG with hx_723)
        store_step with h_ite_v729 as ⟨v729, s118, hinv118, h_v729⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 dropping h_ite_v729
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s118 0#u32 (0) (by scalar_tac) hinv118 h64 as ⟨v730, s119, hinv119, h_v730⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v722 h_v729 dropping
        step as ⟨e_v731, he_v731⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s119 e_v731 (by rw [he_v731]; rfl) h_v722 h_v729 h_v730 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v731, s120, hinv120, h_v731⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 dropping h_v722 h_v729 h_v730 he_v731 e_v731 v722 v729 v730
        step as ⟨e_v732, he_v732⟩
        store_step with Store.builtin_spec_len s120 e_v732 (by rw [he_v732]; rfl) h_v731 hinv120 h64 as ⟨v732, s121, hinv121, h_v732⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 dropping h_v731 he_v732 e_v732 v731
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s121 2#u32 (-2) (by scalar_tac) hinv121 h64 as ⟨v733, s122, hinv122, h_v733⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 h_v732 dropping
        step as ⟨e_v734, he_v734⟩
        store_step with Store.builtin_spec_add s122 e_v734 (by rw [he_v734]; rfl) h_v732 h_v733 hinv122 h64 as ⟨v734, s123, hinv123, h_v734⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v720 h_v721 dropping h_v732 h_v733 he_v734 e_v734 v732 v733
        step as ⟨e_v735, he_v735⟩
        store_step with Store.builtin_spec_extract s123 e_v735 (by rw [he_v735]; rfl) h_v720 h_v721 h_v734 hinv123 h64 as ⟨v735, s124, hinv124, h_v735⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping h_v720 h_v721 h_v734 he_v735 e_v735 v720 v721 v734
        ite_done hinv124 hG with (eo_ite_true_rep _ hx_711 h_v735)
      · ite_branch hbv_711
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v736, s112, hinv112, h_v736⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping
        have h_ite_v743 := (show if_73_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v4 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_73_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s112
          rcases Store.boolean_value_term h_a0 with ⟨hx_737, hbv_737⟩ | ⟨hx_737, hbv_737⟩ | ⟨hx_737, hbv_737⟩
          · ite_branch hbv_737
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v737, s113, hinv113, h_v737⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v738, s114, hinv114, h_v738⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 h_v737 dropping
            step as ⟨e_v739, he_v739⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v739 (by rw [he_v739]; rfl) h_v738 h_v4 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v739, s115, hinv115, h_v739⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 h_v737 dropping h_v738 he_v739 e_v739 v738
            step as ⟨e_v740, he_v740⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v740 (by rw [he_v740]; rfl) h_v737 h_v739 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v740, s116, hinv116, h_v740⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 dropping h_v737 h_v739 he_v740 e_v740 v737 v739
            ite_done hinv116 hG with (eo_ite_true_rep _ hx_737 h_v740)
          · ite_branch hbv_737
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v741, s113, hinv113, h_v741⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 dropping
            step as ⟨e_v742, he_v742⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v742 (by rw [he_v742]; rfl) h_v741 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v742, s114, hinv114, h_v742⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 dropping h_v741 he_v742 e_v742 v741
            ite_done hinv114 hG with (eo_ite_false_rep _ hx_737 h_v742)
          · ite_branch hbv_737
            ite_stuck hinv112 hG with hx_737)
        store_step with h_ite_v743 as ⟨v743, s113, hinv113, h_v743⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 dropping h_ite_v743
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s113 0#u32 (0) (by scalar_tac) hinv113 h64 as ⟨v744, s114, hinv114, h_v744⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v736 h_v743 dropping
        step as ⟨e_v745, he_v745⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v745 (by rw [he_v745]; rfl) h_v736 h_v743 h_v744 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v745, s115, hinv115, h_v745⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping h_v736 h_v743 h_v744 he_v745 e_v745 v736 v743 v744
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s115 1#u32 (1) (by scalar_tac) hinv115 h64 as ⟨v746, s116, hinv116, h_v746⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v747, s117, hinv117, h_v747⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 dropping
        have h_ite_v754 := (show if_74_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 v4 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_74_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s117
          rcases Store.boolean_value_term h_a0 with ⟨hx_748, hbv_748⟩ | ⟨hx_748, hbv_748⟩ | ⟨hx_748, hbv_748⟩
          · ite_branch hbv_748
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v748, s118, hinv118, h_v748⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v749, s119, hinv119, h_v749⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 h_v748 dropping
            step as ⟨e_v750, he_v750⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v750 (by rw [he_v750]; rfl) h_v749 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v750, s120, hinv120, h_v750⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 h_v748 dropping h_v749 he_v750 e_v750 v749
            step as ⟨e_v751, he_v751⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v751 (by rw [he_v751]; rfl) h_v748 h_v750 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v751, s121, hinv121, h_v751⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 dropping h_v748 h_v750 he_v751 e_v751 v748 v750
            ite_done hinv121 hG with (eo_ite_true_rep _ hx_748 h_v751)
          · ite_branch hbv_748
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v752, s118, hinv118, h_v752⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 dropping
            step as ⟨e_v753, he_v753⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v753 (by rw [he_v753]; rfl) h_v752 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v753, s119, hinv119, h_v753⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 dropping h_v752 he_v753 e_v753 v752
            ite_done hinv119 hG with (eo_ite_false_rep _ hx_748 h_v753)
          · ite_branch hbv_748
            ite_stuck hinv117 hG with hx_748)
        store_step with h_ite_v754 as ⟨v754, s118, hinv118, h_v754⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 dropping h_ite_v754
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s118 0#u32 (0) (by scalar_tac) hinv118 h64 as ⟨v755, s119, hinv119, h_v755⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 h_v747 h_v754 dropping
        step as ⟨e_v756, he_v756⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s119 e_v756 (by rw [he_v756]; rfl) h_v747 h_v754 h_v755 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v756, s120, hinv120, h_v756⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 dropping h_v747 h_v754 h_v755 he_v756 e_v756 v747 v754 v755
        step as ⟨e_v757, he_v757⟩
        store_step with Store.builtin_spec_len s120 e_v757 (by rw [he_v757]; rfl) h_v756 hinv120 h64 as ⟨v757, s121, hinv121, h_v757⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 h_v745 h_v746 dropping h_v756 he_v757 e_v757 v756
        step as ⟨e_v758, he_v758⟩
        store_step with Store.builtin_spec_extract s121 e_v758 (by rw [he_v758]; rfl) h_v745 h_v746 h_v757 hinv121 h64 as ⟨v758, s122, hinv122, h_v758⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping h_v745 h_v746 h_v757 he_v758 e_v758 v745 v746 v757
        ite_done hinv122 hG with (eo_ite_false_rep _ hx_711 h_v758)
      · ite_branch hbv_711
        ite_stuck hinv111 hG with hx_711)
    store_step with h_ite_v759 as ⟨v759, s112, hinv112, h_v759⟩ growing hG carrying h_a0 h_v4 h_v709 h_v710 dropping h_ite_v759
    step as ⟨e_v760, he_v760⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v760 (by rw [he_v760]; rfl) h_v710 h_v759 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v760, s113, hinv113, h_v760⟩ growing hG carrying h_a0 h_v4 h_v709 dropping h_v710 h_v759 he_v760 e_v760 v710 v759
    store_step with ih.eo__24str_5fflatten s113 v760 _ hinv113 h64 (hG.rem hrem) h_v760 as ⟨v761, s114, hinv114, h_v761⟩ growing hG carrying h_a0 h_v4 h_v709 dropping h_v760 v760
    step as ⟨e_v762, he_v762⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v762 (by rw [he_v762]; rfl) h_v709 h_v761 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v762, s115, hinv115, h_v762⟩ growing hG carrying h_a0 h_v4 dropping h_v709 h_v761 he_v762 e_v762 v709 v761
    ite_done hinv115 hG with (eo_ite_true_rep _ hx_709 h_v762)
  · ite_branch hbv_709
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s109 hinv109 h64 as ⟨v763, s110, hinv110, h_v763⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v812 := (show if_82_eo__24eo_5fprog_5fconcat_5fcprop s110 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_82_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s110
      rcases Store.boolean_value_term h_a0 with ⟨hx_764, hbv_764⟩ | ⟨hx_764, hbv_764⟩ | ⟨hx_764, hbv_764⟩
      · ite_branch hbv_764
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v764, s111, hinv111, h_v764⟩ growing hG carrying h_a0 h_v4 h_v763 dropping
        have h_ite_v771 := (show if_77_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_77_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s111
          rcases Store.boolean_value_term h_a0 with ⟨hx_765, hbv_765⟩ | ⟨hx_765, hbv_765⟩ | ⟨hx_765, hbv_765⟩
          · ite_branch hbv_765
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v765, s112, hinv112, h_v765⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v766, s113, hinv113, h_v766⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 h_v765 dropping
            step as ⟨e_v767, he_v767⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v767 (by rw [he_v767]; rfl) h_v766 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v767, s114, hinv114, h_v767⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 h_v765 dropping h_v766 he_v767 e_v767 v766
            step as ⟨e_v768, he_v768⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v768 (by rw [he_v768]; rfl) h_v765 h_v767 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v768, s115, hinv115, h_v768⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 dropping h_v765 h_v767 he_v768 e_v768 v765 v767
            ite_done hinv115 hG with (eo_ite_true_rep _ hx_765 h_v768)
          · ite_branch hbv_765
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v769, s112, hinv112, h_v769⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 dropping
            step as ⟨e_v770, he_v770⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v770 (by rw [he_v770]; rfl) h_v769 h_v4 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v770, s113, hinv113, h_v770⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 dropping h_v769 he_v770 e_v770 v769
            ite_done hinv113 hG with (eo_ite_false_rep _ hx_765 h_v770)
          · ite_branch hbv_765
            ite_stuck hinv111 hG with hx_765)
        store_step with h_ite_v771 as ⟨v771, s112, hinv112, h_v771⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 dropping h_ite_v771
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s112 0#u32 (0) (by scalar_tac) hinv112 h64 as ⟨v772, s113, hinv113, h_v772⟩ growing hG carrying h_a0 h_v4 h_v763 h_v764 h_v771 dropping
        step as ⟨e_v773, he_v773⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s113 e_v773 (by rw [he_v773]; rfl) h_v764 h_v771 h_v772 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v773, s114, hinv114, h_v773⟩ growing hG carrying h_a0 h_v4 h_v763 dropping h_v764 h_v771 h_v772 he_v773 e_v773 v764 v771 v772
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s114 0#u32 (0) (by scalar_tac) hinv114 h64 as ⟨v774, s115, hinv115, h_v774⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s115 hinv115 h64 as ⟨v775, s116, hinv116, h_v775⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 dropping
        have h_ite_v782 := (show if_78_eo__24eo_5fprog_5fconcat_5fcprop s116 a0 v4 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_78_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s116
          rcases Store.boolean_value_term h_a0 with ⟨hx_776, hbv_776⟩ | ⟨hx_776, hbv_776⟩ | ⟨hx_776, hbv_776⟩
          · ite_branch hbv_776
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v776, s117, hinv117, h_v776⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v777, s118, hinv118, h_v777⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 h_v776 dropping
            step as ⟨e_v778, he_v778⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v778 (by rw [he_v778]; rfl) h_v777 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v778, s119, hinv119, h_v778⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 h_v776 dropping h_v777 he_v778 e_v778 v777
            step as ⟨e_v779, he_v779⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v779 (by rw [he_v779]; rfl) h_v776 h_v778 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v779, s120, hinv120, h_v779⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 dropping h_v776 h_v778 he_v779 e_v779 v776 v778
            ite_done hinv120 hG with (eo_ite_true_rep _ hx_776 h_v779)
          · ite_branch hbv_776
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v780, s117, hinv117, h_v780⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 dropping
            step as ⟨e_v781, he_v781⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v781 (by rw [he_v781]; rfl) h_v780 h_v4 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v781, s118, hinv118, h_v781⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 dropping h_v780 he_v781 e_v781 v780
            ite_done hinv118 hG with (eo_ite_false_rep _ hx_776 h_v781)
          · ite_branch hbv_776
            ite_stuck hinv116 hG with hx_776)
        store_step with h_ite_v782 as ⟨v782, s117, hinv117, h_v782⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 dropping h_ite_v782
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s117 0#u32 (0) (by scalar_tac) hinv117 h64 as ⟨v783, s118, hinv118, h_v783⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v775 h_v782 dropping
        step as ⟨e_v784, he_v784⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s118 e_v784 (by rw [he_v784]; rfl) h_v775 h_v782 h_v783 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v784, s119, hinv119, h_v784⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 dropping h_v775 h_v782 h_v783 he_v784 e_v784 v775 v782 v783
        step as ⟨e_v785, he_v785⟩
        store_step with Store.builtin_spec_len s119 e_v785 (by rw [he_v785]; rfl) h_v784 hinv119 h64 as ⟨v785, s120, hinv120, h_v785⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 dropping h_v784 he_v785 e_v785 v784
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s120 2#u32 (-2) (by scalar_tac) hinv120 h64 as ⟨v786, s121, hinv121, h_v786⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 h_v785 dropping
        step as ⟨e_v787, he_v787⟩
        store_step with Store.builtin_spec_add s121 e_v787 (by rw [he_v787]; rfl) h_v785 h_v786 hinv121 h64 as ⟨v787, s122, hinv122, h_v787⟩ growing hG carrying h_a0 h_v4 h_v763 h_v773 h_v774 dropping h_v785 h_v786 he_v787 e_v787 v785 v786
        step as ⟨e_v788, he_v788⟩
        store_step with Store.builtin_spec_extract s122 e_v788 (by rw [he_v788]; rfl) h_v773 h_v774 h_v787 hinv122 h64 as ⟨v788, s123, hinv123, h_v788⟩ growing hG carrying h_a0 h_v4 h_v763 dropping h_v773 h_v774 h_v787 he_v788 hinv122 e_v788 s122 v773 v774 v787
        ite_done hinv123 hG with (eo_ite_true_rep _ hx_764 h_v788)
      · ite_branch hbv_764
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v789, s111, hinv111, h_v789⟩ growing hG carrying h_a0 h_v4 h_v763 dropping
        have h_ite_v796 := (show if_79_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_79_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s111
          rcases Store.boolean_value_term h_a0 with ⟨hx_790, hbv_790⟩ | ⟨hx_790, hbv_790⟩ | ⟨hx_790, hbv_790⟩
          · ite_branch hbv_790
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v790, s112, hinv112, h_v790⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v791, s113, hinv113, h_v791⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 h_v790 dropping
            step as ⟨e_v792, he_v792⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v792 (by rw [he_v792]; rfl) h_v791 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v792, s114, hinv114, h_v792⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 h_v790 dropping h_v791 he_v792 e_v792 v791
            step as ⟨e_v793, he_v793⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v793 (by rw [he_v793]; rfl) h_v790 h_v792 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v793, s115, hinv115, h_v793⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 dropping h_v790 h_v792 he_v793 e_v793 v790 v792
            ite_done hinv115 hG with (eo_ite_true_rep _ hx_790 h_v793)
          · ite_branch hbv_790
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v794, s112, hinv112, h_v794⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 dropping
            step as ⟨e_v795, he_v795⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v795 (by rw [he_v795]; rfl) h_v794 h_v4 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v795, s113, hinv113, h_v795⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 dropping h_v794 he_v795 e_v795 v794
            ite_done hinv113 hG with (eo_ite_false_rep _ hx_790 h_v795)
          · ite_branch hbv_790
            ite_stuck hinv111 hG with hx_790)
        store_step with h_ite_v796 as ⟨v796, s112, hinv112, h_v796⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 dropping h_ite_v796
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s112 0#u32 (0) (by scalar_tac) hinv112 h64 as ⟨v797, s113, hinv113, h_v797⟩ growing hG carrying h_a0 h_v4 h_v763 h_v789 h_v796 dropping
        step as ⟨e_v798, he_v798⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s113 e_v798 (by rw [he_v798]; rfl) h_v789 h_v796 h_v797 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v798, s114, hinv114, h_v798⟩ growing hG carrying h_a0 h_v4 h_v763 dropping h_v789 h_v796 h_v797 he_v798 e_v798 v789 v796 v797
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s114 1#u32 (1) (by scalar_tac) hinv114 h64 as ⟨v799, s115, hinv115, h_v799⟩ growing hG carrying h_a0 h_v4 h_v763 h_v798 dropping hinv114 s114
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s115 hinv115 h64 as ⟨v800, s116, hinv116, h_v800⟩ growing hG carrying h_a0 h_v4 h_v763 h_v798 h_v799 dropping hinv115 s115
        have h_ite_v807 := (show if_80_eo__24eo_5fprog_5fconcat_5fcprop s116 a0 v4 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_80_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s116
          rcases Store.boolean_value_term h_a0 with ⟨hx_801, hbv_801⟩ | ⟨hx_801, hbv_801⟩ | ⟨hx_801, hbv_801⟩
          · ite_branch hbv_801
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v801, s117, hinv117, h_v801⟩ growing hG carrying h_v4 h_v763 h_v798 h_v799 h_v800 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v802, s118, hinv118, h_v802⟩ growing hG carrying h_v4 h_v763 h_v798 h_v799 h_v800 h_v801 dropping
            step as ⟨e_v803, he_v803⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v803 (by rw [he_v803]; rfl) h_v802 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v803, s119, hinv119, h_v803⟩ growing hG carrying h_v4 h_v763 h_v798 h_v799 h_v800 h_v801 dropping h_v802 he_v803 e_v803 v802
            step as ⟨e_v804, he_v804⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v804 (by rw [he_v804]; rfl) h_v801 h_v803 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v804, s120, hinv120, h_v804⟩ growing hG carrying h_v4 h_v763 h_v798 h_v799 h_v800 dropping h_v801 h_v803 he_v804 e_v804 v801 v803
            ite_done hinv120 hG with (eo_ite_true_rep _ hx_801 h_v804)
          · ite_branch hbv_801
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v805, s117, hinv117, h_v805⟩ growing hG carrying h_v4 h_v763 h_v798 h_v799 h_v800 dropping h_a0
            step as ⟨e_v806, he_v806⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v806 (by rw [he_v806]; rfl) h_v805 h_v4 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v806, s118, hinv118, h_v806⟩ growing hG carrying h_v763 h_v798 h_v799 h_v800 dropping h_v4 h_v805 he_v806 e_v806 v4 v805
            ite_done hinv118 hG with (eo_ite_false_rep _ hx_801 h_v806)
          · ite_branch hbv_801
            ite_stuck hinv116 hG with hx_801)
        store_step with h_ite_v807 as ⟨v807, s117, hinv117, h_v807⟩ growing hG carrying h_v763 h_v798 h_v799 h_v800 dropping h_a0 h_ite_v807 hinv116 s116 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s117 0#u32 (0) (by scalar_tac) hinv117 h64 as ⟨v808, s118, hinv118, h_v808⟩ growing hG carrying h_v763 h_v798 h_v799 h_v800 h_v807 dropping hinv117 s117
        step as ⟨e_v809, he_v809⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s118 e_v809 (by rw [he_v809]; rfl) h_v800 h_v807 h_v808 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v809, s119, hinv119, h_v809⟩ growing hG carrying h_v763 h_v798 h_v799 dropping h_v800 h_v807 h_v808 he_v809 hinv118 e_v809 s118 v800 v807 v808
        step as ⟨e_v810, he_v810⟩
        store_step with Store.builtin_spec_len s119 e_v810 (by rw [he_v810]; rfl) h_v809 hinv119 h64 as ⟨v810, s120, hinv120, h_v810⟩ growing hG carrying h_v763 h_v798 h_v799 dropping h_v809 he_v810 hinv119 e_v810 s119 v809
        step as ⟨e_v811, he_v811⟩
        store_step with Store.builtin_spec_extract s120 e_v811 (by rw [he_v811]; rfl) h_v798 h_v799 h_v810 hinv120 h64 as ⟨v811, s121, hinv121, h_v811⟩ growing hG carrying h_v763 dropping h_v798 h_v799 h_v810 he_v811 hinv120 e_v811 s120 v798 v799 v810
        ite_done hinv121 hG with (eo_ite_false_rep _ hx_764 h_v811)
      · ite_branch hbv_764
        ite_stuck hinv110 hG with hx_764)
    store_step with h_ite_v812 as ⟨v812, s111, hinv111, h_v812⟩ growing hG carrying h_v763 dropping h_a0 h_ite_v812 hinv110 s110 v4
    step as ⟨e_v813, he_v813⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s111 e_v813 (by rw [he_v813]; rfl) h_v763 h_v812 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v813, s112, hinv112, h_v813⟩ growing hG carrying dropping h_v763 h_v812 he_v813 hinv111 e_v813 s111 v763 v812
    store_step with ih.eo__24str_5fflatten s112 v813 _ hinv112 h64 (hG.rem hrem) h_v813 as ⟨v814, s113, hinv113, h_v814⟩ growing hG carrying dropping h_v813 hinv112 s112 v813
    ite_done hinv113 hG with (eo_ite_false_rep _ hx_709 h_v814)
  · ite_branch hbv_709
    ite_stuck hinv109 hG with hx_709

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v844 (n : Nat) (ih : Specs n) (s110 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv110 : s110.Inv) (h64 : Platform64) (hrem : s110.remaining ≤ n) (h_a0 : Represents.rep s110 a0 x_a0) (h_v7 : Represents.rep s110 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_86_eo__24eo_5fprog_5fconcat_5fcprop s110 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_86_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s110
  rcases Store.boolean_value_term h_a0 with ⟨hx_816, hbv_816⟩ | ⟨hx_816, hbv_816⟩ | ⟨hx_816, hbv_816⟩
  · ite_branch hbv_816
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v816, s111, hinv111, h_v816⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v817, s112, hinv112, h_v817⟩ growing hG carrying h_a0 h_v7 h_v816 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v818, s113, hinv113, h_v818⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 dropping
    have h_ite_v825 := (show if_84_eo__24eo_5fprog_5fconcat_5fcprop s113 a0 v7 ⦃ r s' => s'.Inv ∧ s113.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_84_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s113
      rcases Store.boolean_value_term h_a0 with ⟨hx_819, hbv_819⟩ | ⟨hx_819, hbv_819⟩ | ⟨hx_819, hbv_819⟩
      · ite_branch hbv_819
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v819, s114, hinv114, h_v819⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s114 hinv114 h64 as ⟨v820, s115, hinv115, h_v820⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 h_v819 dropping
        step as ⟨e_v821, he_v821⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s115 e_v821 (by rw [he_v821]; rfl) h_v820 h_v7 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v821, s116, hinv116, h_v821⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 h_v819 dropping h_v820 he_v821 e_v821 v820
        step as ⟨e_v822, he_v822⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s116 e_v822 (by rw [he_v822]; rfl) h_v819 h_v821 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v822, s117, hinv117, h_v822⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 dropping h_v819 h_v821 he_v822 e_v822 v819 v821
        ite_done hinv117 hG with (eo_ite_true_rep _ hx_819 h_v822)
      · ite_branch hbv_819
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v823, s114, hinv114, h_v823⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 dropping
        step as ⟨e_v824, he_v824⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v824 (by rw [he_v824]; rfl) h_v823 h_v7 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v824, s115, hinv115, h_v824⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 dropping h_v823 he_v824 e_v824 v823
        ite_done hinv115 hG with (eo_ite_false_rep _ hx_819 h_v824)
      · ite_branch hbv_819
        ite_stuck hinv113 hG with hx_819)
    store_step with h_ite_v825 as ⟨v825, s114, hinv114, h_v825⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 dropping h_ite_v825
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s114 1#u32 (1) (by scalar_tac) hinv114 h64 as ⟨v826, s115, hinv115, h_v826⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 h_v818 h_v825 dropping
    step as ⟨e_v827, he_v827⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s115 e_v827 (by rw [he_v827]; rfl) h_v818 h_v825 h_v826 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v827, s116, hinv116, h_v827⟩ growing hG carrying h_a0 h_v7 h_v816 h_v817 dropping h_v818 h_v825 h_v826 he_v827 e_v827 v818 v825 v826
    step as ⟨e_v828, he_v828⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s116 e_v828 (by rw [he_v828]; rfl) h_v817 h_v827 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v828, s117, hinv117, h_v828⟩ growing hG carrying h_a0 h_v7 h_v816 dropping h_v817 h_v827 he_v828 e_v828 v817 v827
    store_step with ih.eo__24str_5fflatten s117 v828 _ hinv117 h64 (hG.rem hrem) h_v828 as ⟨v829, s118, hinv118, h_v829⟩ growing hG carrying h_a0 h_v7 h_v816 dropping h_v828 v828
    step as ⟨e_v830, he_v830⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s118 e_v830 (by rw [he_v830]; rfl) h_v816 h_v829 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v830, s119, hinv119, h_v830⟩ growing hG carrying h_a0 h_v7 dropping h_v816 h_v829 he_v830 hinv118 e_v830 s118 v816 v829
    ite_done hinv119 hG with (eo_ite_true_rep _ hx_816 h_v830)
  · ite_branch hbv_816
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s110 hinv110 h64 as ⟨v831, s111, hinv111, h_v831⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v832, s112, hinv112, h_v832⟩ growing hG carrying h_a0 h_v7 h_v831 dropping hinv111 s111
    have h_ite_v839 := (show if_85_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v7 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_85_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s112
      rcases Store.boolean_value_term h_a0 with ⟨hx_833, hbv_833⟩ | ⟨hx_833, hbv_833⟩ | ⟨hx_833, hbv_833⟩
      · ite_branch hbv_833
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v833, s113, hinv113, h_v833⟩ growing hG carrying h_v7 h_v831 h_v832 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s113 hinv113 h64 as ⟨v834, s114, hinv114, h_v834⟩ growing hG carrying h_v7 h_v831 h_v832 h_v833 dropping
        step as ⟨e_v835, he_v835⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v835 (by rw [he_v835]; rfl) h_v834 h_v7 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v835, s115, hinv115, h_v835⟩ growing hG carrying h_v7 h_v831 h_v832 h_v833 dropping h_v834 he_v835 e_v835 v834
        step as ⟨e_v836, he_v836⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v836 (by rw [he_v836]; rfl) h_v833 h_v835 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v836, s116, hinv116, h_v836⟩ growing hG carrying h_v7 h_v831 h_v832 dropping h_v833 h_v835 he_v836 e_v836 v833 v835
        ite_done hinv116 hG with (eo_ite_true_rep _ hx_833 h_v836)
      · ite_branch hbv_833
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v837, s113, hinv113, h_v837⟩ growing hG carrying h_v7 h_v831 h_v832 dropping h_a0
        step as ⟨e_v838, he_v838⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v838 (by rw [he_v838]; rfl) h_v837 h_v7 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v838, s114, hinv114, h_v838⟩ growing hG carrying h_v831 h_v832 dropping h_v7 h_v837 he_v838 e_v838 v7 v837
        ite_done hinv114 hG with (eo_ite_false_rep _ hx_833 h_v838)
      · ite_branch hbv_833
        ite_stuck hinv112 hG with hx_833)
    store_step with h_ite_v839 as ⟨v839, s113, hinv113, h_v839⟩ growing hG carrying h_v831 h_v832 dropping h_a0 h_ite_v839 hinv112 s112 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by scalar_tac) hinv113 h64 as ⟨v840, s114, hinv114, h_v840⟩ growing hG carrying h_v831 h_v832 h_v839 dropping hinv113 s113
    step as ⟨e_v841, he_v841⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v841 (by rw [he_v841]; rfl) h_v832 h_v839 h_v840 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v841, s115, hinv115, h_v841⟩ growing hG carrying h_v831 dropping h_v832 h_v839 h_v840 he_v841 hinv114 e_v841 s114 v832 v839 v840
    step as ⟨e_v842, he_v842⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s115 e_v842 (by rw [he_v842]; rfl) h_v831 h_v841 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v842, s116, hinv116, h_v842⟩ growing hG carrying dropping h_v831 h_v841 he_v842 hinv115 e_v842 s115 v831 v841
    store_step with ih.eo__24str_5fflatten s116 v842 _ hinv116 h64 (hG.rem hrem) h_v842 as ⟨v843, s117, hinv117, h_v843⟩ growing hG carrying dropping h_v842 hinv116 s116 v842
    ite_done hinv117 hG with (eo_ite_false_rep _ hx_816 h_v843)
  · ite_branch hbv_816
    ite_stuck hinv110 hG with hx_816

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v956 (n : Nat) (ih : Specs n) (s116 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv116 : s116.Inv) (h64 : Platform64) (hrem : s116.remaining ≤ n) (h_a0 : Represents.rep s116 a0 x_a0) (h_v4 : Represents.rep s116 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_99_eo__24eo_5fprog_5fconcat_5fcprop s116 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_99_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s116
  rcases Store.boolean_value_term h_a0 with ⟨hx_850, hbv_850⟩ | ⟨hx_850, hbv_850⟩ | ⟨hx_850, hbv_850⟩
  · ite_branch hbv_850
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v850, s117, hinv117, h_v850⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v851, s118, hinv118, h_v851⟩ growing hG carrying h_a0 h_v4 h_v850 dropping
    have h_ite_v900 := (show if_92_eo__24eo_5fprog_5fconcat_5fcprop s118 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s118.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_92_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s118
      rcases Store.boolean_value_term h_a0 with ⟨hx_852, hbv_852⟩ | ⟨hx_852, hbv_852⟩ | ⟨hx_852, hbv_852⟩
      · ite_branch hbv_852
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v852, s119, hinv119, h_v852⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping
        have h_ite_v859 := (show if_87_eo__24eo_5fprog_5fconcat_5fcprop s119 a0 v4 ⦃ r s' => s'.Inv ∧ s119.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_87_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s119
          rcases Store.boolean_value_term h_a0 with ⟨hx_853, hbv_853⟩ | ⟨hx_853, hbv_853⟩ | ⟨hx_853, hbv_853⟩
          · ite_branch hbv_853
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v853, s120, hinv120, h_v853⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s120 hinv120 h64 as ⟨v854, s121, hinv121, h_v854⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 h_v853 dropping
            step as ⟨e_v855, he_v855⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v855 (by rw [he_v855]; rfl) h_v854 h_v4 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v855, s122, hinv122, h_v855⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 h_v853 dropping h_v854 he_v855 e_v855 v854
            step as ⟨e_v856, he_v856⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s122 e_v856 (by rw [he_v856]; rfl) h_v853 h_v855 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v856, s123, hinv123, h_v856⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 dropping h_v853 h_v855 he_v856 e_v856 v853 v855
            ite_done hinv123 hG with (eo_ite_true_rep _ hx_853 h_v856)
          · ite_branch hbv_853
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v857, s120, hinv120, h_v857⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 dropping
            step as ⟨e_v858, he_v858⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v858 (by rw [he_v858]; rfl) h_v857 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v858, s121, hinv121, h_v858⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 dropping h_v857 he_v858 e_v858 v857
            ite_done hinv121 hG with (eo_ite_false_rep _ hx_853 h_v858)
          · ite_branch hbv_853
            ite_stuck hinv119 hG with hx_853)
        store_step with h_ite_v859 as ⟨v859, s120, hinv120, h_v859⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 dropping h_ite_v859
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by scalar_tac) hinv120 h64 as ⟨v860, s121, hinv121, h_v860⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v852 h_v859 dropping
        step as ⟨e_v861, he_v861⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s121 e_v861 (by rw [he_v861]; rfl) h_v852 h_v859 h_v860 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v861, s122, hinv122, h_v861⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping h_v852 h_v859 h_v860 he_v861 e_v861 v852 v859 v860
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s122 0#u32 (0) (by scalar_tac) hinv122 h64 as ⟨v862, s123, hinv123, h_v862⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v863, s124, hinv124, h_v863⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 dropping
        have h_ite_v870 := (show if_88_eo__24eo_5fprog_5fconcat_5fcprop s124 a0 v4 ⦃ r s' => s'.Inv ∧ s124.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_88_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s124
          rcases Store.boolean_value_term h_a0 with ⟨hx_864, hbv_864⟩ | ⟨hx_864, hbv_864⟩ | ⟨hx_864, hbv_864⟩
          · ite_branch hbv_864
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v864, s125, hinv125, h_v864⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s125 hinv125 h64 as ⟨v865, s126, hinv126, h_v865⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 h_v864 dropping
            step as ⟨e_v866, he_v866⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s126 e_v866 (by rw [he_v866]; rfl) h_v865 h_v4 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v866, s127, hinv127, h_v866⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 h_v864 dropping h_v865 he_v866 e_v866 v865
            step as ⟨e_v867, he_v867⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s127 e_v867 (by rw [he_v867]; rfl) h_v864 h_v866 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v867, s128, hinv128, h_v867⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 dropping h_v864 h_v866 he_v867 e_v867 v864 v866
            ite_done hinv128 hG with (eo_ite_true_rep _ hx_864 h_v867)
          · ite_branch hbv_864
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v868, s125, hinv125, h_v868⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 dropping
            step as ⟨e_v869, he_v869⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v869 (by rw [he_v869]; rfl) h_v868 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v869, s126, hinv126, h_v869⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 dropping h_v868 he_v869 e_v869 v868
            ite_done hinv126 hG with (eo_ite_false_rep _ hx_864 h_v869)
          · ite_branch hbv_864
            ite_stuck hinv124 hG with hx_864)
        store_step with h_ite_v870 as ⟨v870, s125, hinv125, h_v870⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 dropping h_ite_v870
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s125 0#u32 (0) (by scalar_tac) hinv125 h64 as ⟨v871, s126, hinv126, h_v871⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v863 h_v870 dropping
        step as ⟨e_v872, he_v872⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s126 e_v872 (by rw [he_v872]; rfl) h_v863 h_v870 h_v871 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v872, s127, hinv127, h_v872⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 dropping h_v863 h_v870 h_v871 he_v872 e_v872 v863 v870 v871
        step as ⟨e_v873, he_v873⟩
        store_step with Store.builtin_spec_len s127 e_v873 (by rw [he_v873]; rfl) h_v872 hinv127 h64 as ⟨v873, s128, hinv128, h_v873⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 dropping h_v872 he_v873 e_v873 v872
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s128 2#u32 (-2) (by scalar_tac) hinv128 h64 as ⟨v874, s129, hinv129, h_v874⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 h_v873 dropping
        step as ⟨e_v875, he_v875⟩
        store_step with Store.builtin_spec_add s129 e_v875 (by rw [he_v875]; rfl) h_v873 h_v874 hinv129 h64 as ⟨v875, s130, hinv130, h_v875⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v861 h_v862 dropping h_v873 h_v874 he_v875 e_v875 v873 v874
        step as ⟨e_v876, he_v876⟩
        store_step with Store.builtin_spec_extract s130 e_v876 (by rw [he_v876]; rfl) h_v861 h_v862 h_v875 hinv130 h64 as ⟨v876, s131, hinv131, h_v876⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping h_v861 h_v862 h_v875 he_v876 e_v876 v861 v862 v875
        ite_done hinv131 hG with (eo_ite_true_rep _ hx_852 h_v876)
      · ite_branch hbv_852
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v877, s119, hinv119, h_v877⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping
        have h_ite_v884 := (show if_89_eo__24eo_5fprog_5fconcat_5fcprop s119 a0 v4 ⦃ r s' => s'.Inv ∧ s119.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_89_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s119
          rcases Store.boolean_value_term h_a0 with ⟨hx_878, hbv_878⟩ | ⟨hx_878, hbv_878⟩ | ⟨hx_878, hbv_878⟩
          · ite_branch hbv_878
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v878, s120, hinv120, h_v878⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s120 hinv120 h64 as ⟨v879, s121, hinv121, h_v879⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 h_v878 dropping
            step as ⟨e_v880, he_v880⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v880 (by rw [he_v880]; rfl) h_v879 h_v4 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v880, s122, hinv122, h_v880⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 h_v878 dropping h_v879 he_v880 e_v880 v879
            step as ⟨e_v881, he_v881⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s122 e_v881 (by rw [he_v881]; rfl) h_v878 h_v880 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v881, s123, hinv123, h_v881⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 dropping h_v878 h_v880 he_v881 e_v881 v878 v880
            ite_done hinv123 hG with (eo_ite_true_rep _ hx_878 h_v881)
          · ite_branch hbv_878
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v882, s120, hinv120, h_v882⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 dropping
            step as ⟨e_v883, he_v883⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v883 (by rw [he_v883]; rfl) h_v882 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v883, s121, hinv121, h_v883⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 dropping h_v882 he_v883 e_v883 v882
            ite_done hinv121 hG with (eo_ite_false_rep _ hx_878 h_v883)
          · ite_branch hbv_878
            ite_stuck hinv119 hG with hx_878)
        store_step with h_ite_v884 as ⟨v884, s120, hinv120, h_v884⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 dropping h_ite_v884
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by scalar_tac) hinv120 h64 as ⟨v885, s121, hinv121, h_v885⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v877 h_v884 dropping
        step as ⟨e_v886, he_v886⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s121 e_v886 (by rw [he_v886]; rfl) h_v877 h_v884 h_v885 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v886, s122, hinv122, h_v886⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping h_v877 h_v884 h_v885 he_v886 e_v886 v877 v884 v885
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s122 1#u32 (1) (by scalar_tac) hinv122 h64 as ⟨v887, s123, hinv123, h_v887⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v888, s124, hinv124, h_v888⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 dropping
        have h_ite_v895 := (show if_90_eo__24eo_5fprog_5fconcat_5fcprop s124 a0 v4 ⦃ r s' => s'.Inv ∧ s124.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_90_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s124
          rcases Store.boolean_value_term h_a0 with ⟨hx_889, hbv_889⟩ | ⟨hx_889, hbv_889⟩ | ⟨hx_889, hbv_889⟩
          · ite_branch hbv_889
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v889, s125, hinv125, h_v889⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s125 hinv125 h64 as ⟨v890, s126, hinv126, h_v890⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 h_v889 dropping
            step as ⟨e_v891, he_v891⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s126 e_v891 (by rw [he_v891]; rfl) h_v890 h_v4 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v891, s127, hinv127, h_v891⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 h_v889 dropping h_v890 he_v891 e_v891 v890
            step as ⟨e_v892, he_v892⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s127 e_v892 (by rw [he_v892]; rfl) h_v889 h_v891 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v892, s128, hinv128, h_v892⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 dropping h_v889 h_v891 he_v892 e_v892 v889 v891
            ite_done hinv128 hG with (eo_ite_true_rep _ hx_889 h_v892)
          · ite_branch hbv_889
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v893, s125, hinv125, h_v893⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 dropping
            step as ⟨e_v894, he_v894⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v894 (by rw [he_v894]; rfl) h_v893 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v894, s126, hinv126, h_v894⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 dropping h_v893 he_v894 e_v894 v893
            ite_done hinv126 hG with (eo_ite_false_rep _ hx_889 h_v894)
          · ite_branch hbv_889
            ite_stuck hinv124 hG with hx_889)
        store_step with h_ite_v895 as ⟨v895, s125, hinv125, h_v895⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 dropping h_ite_v895
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s125 0#u32 (0) (by scalar_tac) hinv125 h64 as ⟨v896, s126, hinv126, h_v896⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 h_v888 h_v895 dropping
        step as ⟨e_v897, he_v897⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s126 e_v897 (by rw [he_v897]; rfl) h_v888 h_v895 h_v896 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v897, s127, hinv127, h_v897⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 dropping h_v888 h_v895 h_v896 he_v897 e_v897 v888 v895 v896
        step as ⟨e_v898, he_v898⟩
        store_step with Store.builtin_spec_len s127 e_v898 (by rw [he_v898]; rfl) h_v897 hinv127 h64 as ⟨v898, s128, hinv128, h_v898⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 h_v886 h_v887 dropping h_v897 he_v898 e_v898 v897
        step as ⟨e_v899, he_v899⟩
        store_step with Store.builtin_spec_extract s128 e_v899 (by rw [he_v899]; rfl) h_v886 h_v887 h_v898 hinv128 h64 as ⟨v899, s129, hinv129, h_v899⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping h_v886 h_v887 h_v898 he_v899 e_v899 v886 v887 v898
        ite_done hinv129 hG with (eo_ite_false_rep _ hx_852 h_v899)
      · ite_branch hbv_852
        ite_stuck hinv118 hG with hx_852)
    store_step with h_ite_v900 as ⟨v900, s119, hinv119, h_v900⟩ growing hG carrying h_a0 h_v4 h_v850 h_v851 dropping h_ite_v900
    step as ⟨e_v901, he_v901⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v901 (by rw [he_v901]; rfl) h_v851 h_v900 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v901, s120, hinv120, h_v901⟩ growing hG carrying h_a0 h_v4 h_v850 dropping h_v851 h_v900 he_v901 e_v901 v851 v900
    store_step with ih.eo__24str_5fflatten s120 v901 _ hinv120 h64 (hG.rem hrem) h_v901 as ⟨v902, s121, hinv121, h_v902⟩ growing hG carrying h_a0 h_v4 h_v850 dropping h_v901 v901
    step as ⟨e_v903, he_v903⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v903 (by rw [he_v903]; rfl) h_v850 h_v902 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v903, s122, hinv122, h_v903⟩ growing hG carrying h_a0 h_v4 dropping h_v850 h_v902 he_v903 e_v903 v850 v902
    ite_done hinv122 hG with (eo_ite_true_rep _ hx_850 h_v903)
  · ite_branch hbv_850
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v904, s117, hinv117, h_v904⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v953 := (show if_98_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_98_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s117
      rcases Store.boolean_value_term h_a0 with ⟨hx_905, hbv_905⟩ | ⟨hx_905, hbv_905⟩ | ⟨hx_905, hbv_905⟩
      · ite_branch hbv_905
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v905, s118, hinv118, h_v905⟩ growing hG carrying h_a0 h_v4 h_v904 dropping
        have h_ite_v912 := (show if_93_eo__24eo_5fprog_5fconcat_5fcprop s118 a0 v4 ⦃ r s' => s'.Inv ∧ s118.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_93_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s118
          rcases Store.boolean_value_term h_a0 with ⟨hx_906, hbv_906⟩ | ⟨hx_906, hbv_906⟩ | ⟨hx_906, hbv_906⟩
          · ite_branch hbv_906
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v906, s119, hinv119, h_v906⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v907, s120, hinv120, h_v907⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 h_v906 dropping
            step as ⟨e_v908, he_v908⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v908 (by rw [he_v908]; rfl) h_v907 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v908, s121, hinv121, h_v908⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 h_v906 dropping h_v907 he_v908 e_v908 v907
            step as ⟨e_v909, he_v909⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v909 (by rw [he_v909]; rfl) h_v906 h_v908 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v909, s122, hinv122, h_v909⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 dropping h_v906 h_v908 he_v909 e_v909 v906 v908
            ite_done hinv122 hG with (eo_ite_true_rep _ hx_906 h_v909)
          · ite_branch hbv_906
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v910, s119, hinv119, h_v910⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 dropping
            step as ⟨e_v911, he_v911⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v911 (by rw [he_v911]; rfl) h_v910 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v911, s120, hinv120, h_v911⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 dropping h_v910 he_v911 e_v911 v910
            ite_done hinv120 hG with (eo_ite_false_rep _ hx_906 h_v911)
          · ite_branch hbv_906
            ite_stuck hinv118 hG with hx_906)
        store_step with h_ite_v912 as ⟨v912, s119, hinv119, h_v912⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 dropping h_ite_v912
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s119 0#u32 (0) (by scalar_tac) hinv119 h64 as ⟨v913, s120, hinv120, h_v913⟩ growing hG carrying h_a0 h_v4 h_v904 h_v905 h_v912 dropping
        step as ⟨e_v914, he_v914⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s120 e_v914 (by rw [he_v914]; rfl) h_v905 h_v912 h_v913 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v914, s121, hinv121, h_v914⟩ growing hG carrying h_a0 h_v4 h_v904 dropping h_v905 h_v912 h_v913 he_v914 e_v914 v905 v912 v913
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s121 0#u32 (0) (by scalar_tac) hinv121 h64 as ⟨v915, s122, hinv122, h_v915⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s122 hinv122 h64 as ⟨v916, s123, hinv123, h_v916⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 dropping
        have h_ite_v923 := (show if_94_eo__24eo_5fprog_5fconcat_5fcprop s123 a0 v4 ⦃ r s' => s'.Inv ∧ s123.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_94_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s123
          rcases Store.boolean_value_term h_a0 with ⟨hx_917, hbv_917⟩ | ⟨hx_917, hbv_917⟩ | ⟨hx_917, hbv_917⟩
          · ite_branch hbv_917
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v917, s124, hinv124, h_v917⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v918, s125, hinv125, h_v918⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 h_v917 dropping
            step as ⟨e_v919, he_v919⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v919 (by rw [he_v919]; rfl) h_v918 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v919, s126, hinv126, h_v919⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 h_v917 dropping h_v918 he_v919 e_v919 v918
            step as ⟨e_v920, he_v920⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s126 e_v920 (by rw [he_v920]; rfl) h_v917 h_v919 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v920, s127, hinv127, h_v920⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 dropping h_v917 h_v919 he_v920 e_v920 v917 v919
            ite_done hinv127 hG with (eo_ite_true_rep _ hx_917 h_v920)
          · ite_branch hbv_917
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v921, s124, hinv124, h_v921⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 dropping
            step as ⟨e_v922, he_v922⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s124 e_v922 (by rw [he_v922]; rfl) h_v921 h_v4 hinv124 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v922, s125, hinv125, h_v922⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 dropping h_v921 he_v922 e_v922 v921
            ite_done hinv125 hG with (eo_ite_false_rep _ hx_917 h_v922)
          · ite_branch hbv_917
            ite_stuck hinv123 hG with hx_917)
        store_step with h_ite_v923 as ⟨v923, s124, hinv124, h_v923⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 dropping h_ite_v923
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s124 0#u32 (0) (by scalar_tac) hinv124 h64 as ⟨v924, s125, hinv125, h_v924⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v916 h_v923 dropping
        step as ⟨e_v925, he_v925⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s125 e_v925 (by rw [he_v925]; rfl) h_v916 h_v923 h_v924 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v925, s126, hinv126, h_v925⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 dropping h_v916 h_v923 h_v924 he_v925 e_v925 v916 v923 v924
        step as ⟨e_v926, he_v926⟩
        store_step with Store.builtin_spec_len s126 e_v926 (by rw [he_v926]; rfl) h_v925 hinv126 h64 as ⟨v926, s127, hinv127, h_v926⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 dropping h_v925 he_v926 e_v926 v925
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s127 2#u32 (-2) (by scalar_tac) hinv127 h64 as ⟨v927, s128, hinv128, h_v927⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 h_v926 dropping
        step as ⟨e_v928, he_v928⟩
        store_step with Store.builtin_spec_add s128 e_v928 (by rw [he_v928]; rfl) h_v926 h_v927 hinv128 h64 as ⟨v928, s129, hinv129, h_v928⟩ growing hG carrying h_a0 h_v4 h_v904 h_v914 h_v915 dropping h_v926 h_v927 he_v928 e_v928 v926 v927
        step as ⟨e_v929, he_v929⟩
        store_step with Store.builtin_spec_extract s129 e_v929 (by rw [he_v929]; rfl) h_v914 h_v915 h_v928 hinv129 h64 as ⟨v929, s130, hinv130, h_v929⟩ growing hG carrying h_a0 h_v4 h_v904 dropping h_v914 h_v915 h_v928 he_v929 hinv129 e_v929 s129 v914 v915 v928
        ite_done hinv130 hG with (eo_ite_true_rep _ hx_905 h_v929)
      · ite_branch hbv_905
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v930, s118, hinv118, h_v930⟩ growing hG carrying h_a0 h_v4 h_v904 dropping
        have h_ite_v937 := (show if_95_eo__24eo_5fprog_5fconcat_5fcprop s118 a0 v4 ⦃ r s' => s'.Inv ∧ s118.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_95_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s118
          rcases Store.boolean_value_term h_a0 with ⟨hx_931, hbv_931⟩ | ⟨hx_931, hbv_931⟩ | ⟨hx_931, hbv_931⟩
          · ite_branch hbv_931
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v931, s119, hinv119, h_v931⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v932, s120, hinv120, h_v932⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 h_v931 dropping
            step as ⟨e_v933, he_v933⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v933 (by rw [he_v933]; rfl) h_v932 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v933, s121, hinv121, h_v933⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 h_v931 dropping h_v932 he_v933 e_v933 v932
            step as ⟨e_v934, he_v934⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v934 (by rw [he_v934]; rfl) h_v931 h_v933 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v934, s122, hinv122, h_v934⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 dropping h_v931 h_v933 he_v934 e_v934 v931 v933
            ite_done hinv122 hG with (eo_ite_true_rep _ hx_931 h_v934)
          · ite_branch hbv_931
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v935, s119, hinv119, h_v935⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 dropping
            step as ⟨e_v936, he_v936⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v936 (by rw [he_v936]; rfl) h_v935 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v936, s120, hinv120, h_v936⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 dropping h_v935 he_v936 e_v936 v935
            ite_done hinv120 hG with (eo_ite_false_rep _ hx_931 h_v936)
          · ite_branch hbv_931
            ite_stuck hinv118 hG with hx_931)
        store_step with h_ite_v937 as ⟨v937, s119, hinv119, h_v937⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 dropping h_ite_v937
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s119 0#u32 (0) (by scalar_tac) hinv119 h64 as ⟨v938, s120, hinv120, h_v938⟩ growing hG carrying h_a0 h_v4 h_v904 h_v930 h_v937 dropping
        step as ⟨e_v939, he_v939⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s120 e_v939 (by rw [he_v939]; rfl) h_v930 h_v937 h_v938 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v939, s121, hinv121, h_v939⟩ growing hG carrying h_a0 h_v4 h_v904 dropping h_v930 h_v937 h_v938 he_v939 e_v939 v930 v937 v938
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s121 1#u32 (1) (by scalar_tac) hinv121 h64 as ⟨v940, s122, hinv122, h_v940⟩ growing hG carrying h_a0 h_v4 h_v904 h_v939 dropping hinv121 s121
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s122 hinv122 h64 as ⟨v941, s123, hinv123, h_v941⟩ growing hG carrying h_a0 h_v4 h_v904 h_v939 h_v940 dropping hinv122 s122
        have h_ite_v948 := (show if_96_eo__24eo_5fprog_5fconcat_5fcprop s123 a0 v4 ⦃ r s' => s'.Inv ∧ s123.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_96_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s123
          rcases Store.boolean_value_term h_a0 with ⟨hx_942, hbv_942⟩ | ⟨hx_942, hbv_942⟩ | ⟨hx_942, hbv_942⟩
          · ite_branch hbv_942
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v942, s124, hinv124, h_v942⟩ growing hG carrying h_v4 h_v904 h_v939 h_v940 h_v941 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s124 hinv124 h64 as ⟨v943, s125, hinv125, h_v943⟩ growing hG carrying h_v4 h_v904 h_v939 h_v940 h_v941 h_v942 dropping
            step as ⟨e_v944, he_v944⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v944 (by rw [he_v944]; rfl) h_v943 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v944, s126, hinv126, h_v944⟩ growing hG carrying h_v4 h_v904 h_v939 h_v940 h_v941 h_v942 dropping h_v943 he_v944 e_v944 v943
            step as ⟨e_v945, he_v945⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s126 e_v945 (by rw [he_v945]; rfl) h_v942 h_v944 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v945, s127, hinv127, h_v945⟩ growing hG carrying h_v4 h_v904 h_v939 h_v940 h_v941 dropping h_v942 h_v944 he_v945 e_v945 v942 v944
            ite_done hinv127 hG with (eo_ite_true_rep _ hx_942 h_v945)
          · ite_branch hbv_942
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s123 hinv123 h64 as ⟨v946, s124, hinv124, h_v946⟩ growing hG carrying h_v4 h_v904 h_v939 h_v940 h_v941 dropping h_a0
            step as ⟨e_v947, he_v947⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s124 e_v947 (by rw [he_v947]; rfl) h_v946 h_v4 hinv124 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v947, s125, hinv125, h_v947⟩ growing hG carrying h_v904 h_v939 h_v940 h_v941 dropping h_v4 h_v946 he_v947 e_v947 v4 v946
            ite_done hinv125 hG with (eo_ite_false_rep _ hx_942 h_v947)
          · ite_branch hbv_942
            ite_stuck hinv123 hG with hx_942)
        store_step with h_ite_v948 as ⟨v948, s124, hinv124, h_v948⟩ growing hG carrying h_v904 h_v939 h_v940 h_v941 dropping h_a0 h_ite_v948 hinv123 s123 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s124 0#u32 (0) (by scalar_tac) hinv124 h64 as ⟨v949, s125, hinv125, h_v949⟩ growing hG carrying h_v904 h_v939 h_v940 h_v941 h_v948 dropping hinv124 s124
        step as ⟨e_v950, he_v950⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s125 e_v950 (by rw [he_v950]; rfl) h_v941 h_v948 h_v949 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v950, s126, hinv126, h_v950⟩ growing hG carrying h_v904 h_v939 h_v940 dropping h_v941 h_v948 h_v949 he_v950 hinv125 e_v950 s125 v941 v948 v949
        step as ⟨e_v951, he_v951⟩
        store_step with Store.builtin_spec_len s126 e_v951 (by rw [he_v951]; rfl) h_v950 hinv126 h64 as ⟨v951, s127, hinv127, h_v951⟩ growing hG carrying h_v904 h_v939 h_v940 dropping h_v950 he_v951 hinv126 e_v951 s126 v950
        step as ⟨e_v952, he_v952⟩
        store_step with Store.builtin_spec_extract s127 e_v952 (by rw [he_v952]; rfl) h_v939 h_v940 h_v951 hinv127 h64 as ⟨v952, s128, hinv128, h_v952⟩ growing hG carrying h_v904 dropping h_v939 h_v940 h_v951 he_v952 hinv127 e_v952 s127 v939 v940 v951
        ite_done hinv128 hG with (eo_ite_false_rep _ hx_905 h_v952)
      · ite_branch hbv_905
        ite_stuck hinv117 hG with hx_905)
    store_step with h_ite_v953 as ⟨v953, s118, hinv118, h_v953⟩ growing hG carrying h_v904 dropping h_a0 h_ite_v953 hinv117 s117 v4
    step as ⟨e_v954, he_v954⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v954 (by rw [he_v954]; rfl) h_v904 h_v953 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v954, s119, hinv119, h_v954⟩ growing hG carrying dropping h_v904 h_v953 he_v954 hinv118 e_v954 s118 v904 v953
    store_step with ih.eo__24str_5fflatten s119 v954 _ hinv119 h64 (hG.rem hrem) h_v954 as ⟨v955, s120, hinv120, h_v955⟩ growing hG carrying dropping h_v954 hinv119 s119 v954
    ite_done hinv120 hG with (eo_ite_false_rep _ hx_850 h_v955)
  · ite_branch hbv_850
    ite_stuck hinv116 hG with hx_850

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v985 (n : Nat) (ih : Specs n) (s117 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv117 : s117.Inv) (h64 : Platform64) (hrem : s117.remaining ≤ n) (h_a0 : Represents.rep s117 a0 x_a0) (h_v7 : Represents.rep s117 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_102_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_102_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s117
  rcases Store.boolean_value_term h_a0 with ⟨hx_957, hbv_957⟩ | ⟨hx_957, hbv_957⟩ | ⟨hx_957, hbv_957⟩
  · ite_branch hbv_957
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v957, s118, hinv118, h_v957⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v958, s119, hinv119, h_v958⟩ growing hG carrying h_a0 h_v7 h_v957 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v959, s120, hinv120, h_v959⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 dropping
    have h_ite_v966 := (show if_100_eo__24eo_5fprog_5fconcat_5fcprop s120 a0 v7 ⦃ r s' => s'.Inv ∧ s120.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_100_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s120
      rcases Store.boolean_value_term h_a0 with ⟨hx_960, hbv_960⟩ | ⟨hx_960, hbv_960⟩ | ⟨hx_960, hbv_960⟩
      · ite_branch hbv_960
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s120 hinv120 h64 as ⟨v960, s121, hinv121, h_v960⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s121 hinv121 h64 as ⟨v961, s122, hinv122, h_v961⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 h_v960 dropping
        step as ⟨e_v962, he_v962⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s122 e_v962 (by rw [he_v962]; rfl) h_v961 h_v7 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v962, s123, hinv123, h_v962⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 h_v960 dropping h_v961 he_v962 e_v962 v961
        step as ⟨e_v963, he_v963⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s123 e_v963 (by rw [he_v963]; rfl) h_v960 h_v962 hinv123 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v963, s124, hinv124, h_v963⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 dropping h_v960 h_v962 he_v963 e_v963 v960 v962
        ite_done hinv124 hG with (eo_ite_true_rep _ hx_960 h_v963)
      · ite_branch hbv_960
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s120 hinv120 h64 as ⟨v964, s121, hinv121, h_v964⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 dropping
        step as ⟨e_v965, he_v965⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v965 (by rw [he_v965]; rfl) h_v964 h_v7 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v965, s122, hinv122, h_v965⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 dropping h_v964 he_v965 e_v965 v964
        ite_done hinv122 hG with (eo_ite_false_rep _ hx_960 h_v965)
      · ite_branch hbv_960
        ite_stuck hinv120 hG with hx_960)
    store_step with h_ite_v966 as ⟨v966, s121, hinv121, h_v966⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 dropping h_ite_v966
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s121 1#u32 (1) (by scalar_tac) hinv121 h64 as ⟨v967, s122, hinv122, h_v967⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 h_v959 h_v966 dropping
    step as ⟨e_v968, he_v968⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s122 e_v968 (by rw [he_v968]; rfl) h_v959 h_v966 h_v967 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v968, s123, hinv123, h_v968⟩ growing hG carrying h_a0 h_v7 h_v957 h_v958 dropping h_v959 h_v966 h_v967 he_v968 e_v968 v959 v966 v967
    step as ⟨e_v969, he_v969⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s123 e_v969 (by rw [he_v969]; rfl) h_v958 h_v968 hinv123 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v969, s124, hinv124, h_v969⟩ growing hG carrying h_a0 h_v7 h_v957 dropping h_v958 h_v968 he_v969 e_v969 v958 v968
    store_step with ih.eo__24str_5fflatten s124 v969 _ hinv124 h64 (hG.rem hrem) h_v969 as ⟨v970, s125, hinv125, h_v970⟩ growing hG carrying h_a0 h_v7 h_v957 dropping h_v969 v969
    step as ⟨e_v971, he_v971⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s125 e_v971 (by rw [he_v971]; rfl) h_v957 h_v970 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v971, s126, hinv126, h_v971⟩ growing hG carrying h_a0 h_v7 dropping h_v957 h_v970 he_v971 hinv125 e_v971 s125 v957 v970
    ite_done hinv126 hG with (eo_ite_true_rep _ hx_957 h_v971)
  · ite_branch hbv_957
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v972, s118, hinv118, h_v972⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s118 hinv118 h64 as ⟨v973, s119, hinv119, h_v973⟩ growing hG carrying h_a0 h_v7 h_v972 dropping hinv118 s118
    have h_ite_v980 := (show if_101_eo__24eo_5fprog_5fconcat_5fcprop s119 a0 v7 ⦃ r s' => s'.Inv ∧ s119.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_101_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s119
      rcases Store.boolean_value_term h_a0 with ⟨hx_974, hbv_974⟩ | ⟨hx_974, hbv_974⟩ | ⟨hx_974, hbv_974⟩
      · ite_branch hbv_974
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v974, s120, hinv120, h_v974⟩ growing hG carrying h_v7 h_v972 h_v973 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s120 hinv120 h64 as ⟨v975, s121, hinv121, h_v975⟩ growing hG carrying h_v7 h_v972 h_v973 h_v974 dropping
        step as ⟨e_v976, he_v976⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v976 (by rw [he_v976]; rfl) h_v975 h_v7 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v976, s122, hinv122, h_v976⟩ growing hG carrying h_v7 h_v972 h_v973 h_v974 dropping h_v975 he_v976 e_v976 v975
        step as ⟨e_v977, he_v977⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s122 e_v977 (by rw [he_v977]; rfl) h_v974 h_v976 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v977, s123, hinv123, h_v977⟩ growing hG carrying h_v7 h_v972 h_v973 dropping h_v974 h_v976 he_v977 e_v977 v974 v976
        ite_done hinv123 hG with (eo_ite_true_rep _ hx_974 h_v977)
      · ite_branch hbv_974
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s119 hinv119 h64 as ⟨v978, s120, hinv120, h_v978⟩ growing hG carrying h_v7 h_v972 h_v973 dropping h_a0
        step as ⟨e_v979, he_v979⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v979 (by rw [he_v979]; rfl) h_v978 h_v7 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v979, s121, hinv121, h_v979⟩ growing hG carrying h_v972 h_v973 dropping h_v7 h_v978 he_v979 e_v979 v7 v978
        ite_done hinv121 hG with (eo_ite_false_rep _ hx_974 h_v979)
      · ite_branch hbv_974
        ite_stuck hinv119 hG with hx_974)
    store_step with h_ite_v980 as ⟨v980, s120, hinv120, h_v980⟩ growing hG carrying h_v972 h_v973 dropping h_a0 h_ite_v980 hinv119 s119 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s120 1#u32 (1) (by scalar_tac) hinv120 h64 as ⟨v981, s121, hinv121, h_v981⟩ growing hG carrying h_v972 h_v973 h_v980 dropping hinv120 s120
    step as ⟨e_v982, he_v982⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s121 e_v982 (by rw [he_v982]; rfl) h_v973 h_v980 h_v981 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v982, s122, hinv122, h_v982⟩ growing hG carrying h_v972 dropping h_v973 h_v980 h_v981 he_v982 hinv121 e_v982 s121 v973 v980 v981
    step as ⟨e_v983, he_v983⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s122 e_v983 (by rw [he_v983]; rfl) h_v972 h_v982 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v983, s123, hinv123, h_v983⟩ growing hG carrying dropping h_v972 h_v982 he_v983 hinv122 e_v983 s122 v972 v982
    store_step with ih.eo__24str_5fflatten s123 v983 _ hinv123 h64 (hG.rem hrem) h_v983 as ⟨v984, s124, hinv124, h_v984⟩ growing hG carrying dropping h_v983 hinv123 s123 v983
    ite_done hinv124 hG with (eo_ite_false_rep _ hx_957 h_v984)
  · ite_branch hbv_957
    ite_stuck hinv117 hG with hx_957

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1006 (n : Nat) (ih : Specs n) (s14 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv14 : s14.Inv) (h64 : Platform64) (hrem : s14.remaining ≤ n) (h_a0 : Represents.rep s14 a0 x_a0) (h_v4 : Represents.rep s14 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_103_eo__24eo_5fprog_5fconcat_5fcprop s14 a0 v4 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_103_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s14
  rcases Store.boolean_value_term h_a0 with ⟨hx_1000, hbv_1000⟩ | ⟨hx_1000, hbv_1000⟩ | ⟨hx_1000, hbv_1000⟩
  · ite_branch hbv_1000
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v1000, s15, hinv15, h_v1000⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v1001, s16, hinv16, h_v1001⟩ growing hG carrying h_v4 h_v1000 dropping
    step as ⟨e_v1002, he_v1002⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s16 e_v1002 (by rw [he_v1002]; rfl) h_v1001 h_v4 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1002, s17, hinv17, h_v1002⟩ growing hG carrying h_v4 h_v1000 dropping h_v1001 he_v1002 e_v1002 v1001
    step as ⟨e_v1003, he_v1003⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s17 e_v1003 (by rw [he_v1003]; rfl) h_v1000 h_v1002 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1003, s18, hinv18, h_v1003⟩ growing hG carrying h_v4 dropping h_v1000 h_v1002 he_v1003 hinv17 e_v1003 s17 v1000 v1002
    ite_done hinv18 hG with (eo_ite_true_rep _ hx_1000 h_v1003)
  · ite_branch hbv_1000
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v1004, s15, hinv15, h_v1004⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v1005, he_v1005⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s15 e_v1005 (by rw [he_v1005]; rfl) h_v1004 h_v4 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1005, s16, hinv16, h_v1005⟩ growing hG carrying dropping h_v1004 h_v4 he_v1005 hinv15 e_v1005 s15 v1004
    ite_done hinv16 hG with (eo_ite_false_rep _ hx_1000 h_v1005)
  · ite_branch hbv_1000
    ite_stuck hinv14 hG with hx_1000

end pathos_compiled_checker
