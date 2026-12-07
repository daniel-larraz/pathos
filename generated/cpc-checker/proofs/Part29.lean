module
public import $PROOFS$.Head
public import $PROOFS$.Part28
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
        store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v1023, s26, hinv26, h_v1023⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1015 h_v1022 dropping
        step as ⟨e_v1024, he_v1024⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1024 (by rw [he_v1024]; rfl) h_v1015 h_v1022 h_v1023 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1024, s27, hinv27, h_v1024⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_v1015 h_v1022 h_v1023 he_v1024 e_v1024 v1015 v1022 v1023
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by scalar_tac) hinv27 h64 as ⟨v1025, s28, hinv28, h_v1025⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 dropping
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
        store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by scalar_tac) hinv30 h64 as ⟨v1034, s31, hinv31, h_v1034⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1033 dropping
        step as ⟨e_v1035, he_v1035⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1035 (by rw [he_v1035]; rfl) h_v1026 h_v1033 h_v1034 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1035, s32, hinv32, h_v1035⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1026 h_v1033 h_v1034 he_v1035 e_v1035 v1026 v1033 v1034
        step as ⟨e_v1036, he_v1036⟩
        store_step with Store.builtin_spec_len s32 e_v1036 (by rw [he_v1036]; rfl) h_v1035 hinv32 h64 as ⟨v1036, s33, hinv33, h_v1036⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1035 he_v1036 e_v1036 v1035
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s33 2#u32 (-2) (by scalar_tac) hinv33 h64 as ⟨v1037, s34, hinv34, h_v1037⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1024 h_v1025 h_v1036 dropping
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
        store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v1048, s26, hinv26, h_v1048⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1040 h_v1047 dropping
        step as ⟨e_v1049, he_v1049⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1049 (by rw [he_v1049]; rfl) h_v1040 h_v1047 h_v1048 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1049, s27, hinv27, h_v1049⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 dropping h_v1040 h_v1047 h_v1048 he_v1049 e_v1049 v1040 v1047 v1048
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s27 1#u32 (1) (by scalar_tac) hinv27 h64 as ⟨v1050, s28, hinv28, h_v1050⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 dropping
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
        store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by scalar_tac) hinv30 h64 as ⟨v1059, s31, hinv31, h_v1059⟩ growing hG carrying h_a0 h_v4 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1058 dropping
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
        store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by scalar_tac) hinv24 h64 as ⟨v1076, s25, hinv25, h_v1076⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1068 h_v1075 dropping
        step as ⟨e_v1077, he_v1077⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s25 e_v1077 (by rw [he_v1077]; rfl) h_v1068 h_v1075 h_v1076 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1077, s26, hinv26, h_v1077⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping h_v1068 h_v1075 h_v1076 he_v1077 e_v1077 v1068 v1075 v1076
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s26 0#u32 (0) (by scalar_tac) hinv26 h64 as ⟨v1078, s27, hinv27, h_v1078⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 dropping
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
        store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v1087, s30, hinv30, h_v1087⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1079 h_v1086 dropping
        step as ⟨e_v1088, he_v1088⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1088 (by rw [he_v1088]; rfl) h_v1079 h_v1086 h_v1087 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1088, s31, hinv31, h_v1088⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 dropping h_v1079 h_v1086 h_v1087 he_v1088 e_v1088 v1079 v1086 v1087
        step as ⟨e_v1089, he_v1089⟩
        store_step with Store.builtin_spec_len s31 e_v1089 (by rw [he_v1089]; rfl) h_v1088 hinv31 h64 as ⟨v1089, s32, hinv32, h_v1089⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 dropping h_v1088 he_v1089 e_v1089 v1088
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s32 2#u32 (-2) (by scalar_tac) hinv32 h64 as ⟨v1090, s33, hinv33, h_v1090⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1077 h_v1078 h_v1089 dropping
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
        store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by scalar_tac) hinv24 h64 as ⟨v1101, s25, hinv25, h_v1101⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1093 h_v1100 dropping
        step as ⟨e_v1102, he_v1102⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s25 e_v1102 (by rw [he_v1102]; rfl) h_v1093 h_v1100 h_v1101 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1102, s26, hinv26, h_v1102⟩ growing hG carrying h_a0 h_v4 h_v1067 dropping h_v1093 h_v1100 h_v1101 he_v1102 e_v1102 v1093 v1100 v1101
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s26 1#u32 (1) (by scalar_tac) hinv26 h64 as ⟨v1103, s27, hinv27, h_v1103⟩ growing hG carrying h_a0 h_v4 h_v1067 h_v1102 dropping hinv26 s26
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
        store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v1112, s30, hinv30, h_v1112⟩ growing hG carrying h_v1067 h_v1102 h_v1103 h_v1104 h_v1111 dropping hinv29 s29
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

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1148 (n : Nat) (ih : Specs n) (s22 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv22 : s22.Inv) (h64 : Platform64) (hrem : s22.remaining ≤ n) (h_a0 : Represents.rep s22 a0 x_a0) (h_v7 : Represents.rep s22 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_119_eo__24eo_5fprog_5fconcat_5fcprop s22 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_119_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s22
  rcases Store.boolean_value_term h_a0 with ⟨hx_1120, hbv_1120⟩ | ⟨hx_1120, hbv_1120⟩ | ⟨hx_1120, hbv_1120⟩
  · ite_branch hbv_1120
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1120, s23, hinv23, h_v1120⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1121, s24, hinv24, h_v1121⟩ growing hG carrying h_a0 h_v7 h_v1120 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1122, s25, hinv25, h_v1122⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 dropping
    have h_ite_v1129 := (show if_117_eo__24eo_5fprog_5fconcat_5fcprop s25 a0 v7 ⦃ r s' => s'.Inv ∧ s25.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_117_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s25
      rcases Store.boolean_value_term h_a0 with ⟨hx_1123, hbv_1123⟩ | ⟨hx_1123, hbv_1123⟩ | ⟨hx_1123, hbv_1123⟩
      · ite_branch hbv_1123
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1123, s26, hinv26, h_v1123⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v1124, s27, hinv27, h_v1124⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 h_v1123 dropping
        step as ⟨e_v1125, he_v1125⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v1125 (by rw [he_v1125]; rfl) h_v1124 h_v7 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1125, s28, hinv28, h_v1125⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 h_v1123 dropping h_v1124 he_v1125 e_v1125 v1124
        step as ⟨e_v1126, he_v1126⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s28 e_v1126 (by rw [he_v1126]; rfl) h_v1123 h_v1125 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1126, s29, hinv29, h_v1126⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 dropping h_v1123 h_v1125 he_v1126 e_v1126 v1123 v1125
        ite_done hinv29 hG with (eo_ite_true_rep _ hx_1123 h_v1126)
      · ite_branch hbv_1123
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1127, s26, hinv26, h_v1127⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 dropping
        step as ⟨e_v1128, he_v1128⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1128 (by rw [he_v1128]; rfl) h_v1127 h_v7 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1128, s27, hinv27, h_v1128⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 dropping h_v1127 he_v1128 e_v1128 v1127
        ite_done hinv27 hG with (eo_ite_false_rep _ hx_1123 h_v1128)
      · ite_branch hbv_1123
        ite_stuck hinv25 hG with hx_1123)
    store_step with h_ite_v1129 as ⟨v1129, s26, hinv26, h_v1129⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 dropping h_ite_v1129
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s26 1#u32 (1) (by scalar_tac) hinv26 h64 as ⟨v1130, s27, hinv27, h_v1130⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 h_v1122 h_v1129 dropping
    step as ⟨e_v1131, he_v1131⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1131 (by rw [he_v1131]; rfl) h_v1122 h_v1129 h_v1130 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1131, s28, hinv28, h_v1131⟩ growing hG carrying h_a0 h_v7 h_v1120 h_v1121 dropping h_v1122 h_v1129 h_v1130 he_v1131 e_v1131 v1122 v1129 v1130
    step as ⟨e_v1132, he_v1132⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s28 e_v1132 (by rw [he_v1132]; rfl) h_v1121 h_v1131 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1132, s29, hinv29, h_v1132⟩ growing hG carrying h_a0 h_v7 h_v1120 dropping h_v1121 h_v1131 he_v1132 e_v1132 v1121 v1131
    store_step with ih.eo__24str_5fflatten s29 v1132 _ hinv29 h64 (hG.rem hrem) h_v1132 as ⟨v1133, s30, hinv30, h_v1133⟩ growing hG carrying h_a0 h_v7 h_v1120 dropping h_v1132 v1132
    step as ⟨e_v1134, he_v1134⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1134 (by rw [he_v1134]; rfl) h_v1120 h_v1133 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1134, s31, hinv31, h_v1134⟩ growing hG carrying h_a0 h_v7 dropping h_v1120 h_v1133 he_v1134 hinv30 e_v1134 s30 v1120 v1133
    ite_done hinv31 hG with (eo_ite_true_rep _ hx_1120 h_v1134)
  · ite_branch hbv_1120
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v1135, s23, hinv23, h_v1135⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v1136, s24, hinv24, h_v1136⟩ growing hG carrying h_a0 h_v7 h_v1135 dropping hinv23 s23
    have h_ite_v1143 := (show if_118_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v7 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_118_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s24
      rcases Store.boolean_value_term h_a0 with ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩
      · ite_branch hbv_1137
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1137, s25, hinv25, h_v1137⟩ growing hG carrying h_v7 h_v1135 h_v1136 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v1138, s26, hinv26, h_v1138⟩ growing hG carrying h_v7 h_v1135 h_v1136 h_v1137 dropping
        step as ⟨e_v1139, he_v1139⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1139 (by rw [he_v1139]; rfl) h_v1138 h_v7 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1139, s27, hinv27, h_v1139⟩ growing hG carrying h_v7 h_v1135 h_v1136 h_v1137 dropping h_v1138 he_v1139 e_v1139 v1138
        step as ⟨e_v1140, he_v1140⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1140 (by rw [he_v1140]; rfl) h_v1137 h_v1139 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1140, s28, hinv28, h_v1140⟩ growing hG carrying h_v7 h_v1135 h_v1136 dropping h_v1137 h_v1139 he_v1140 e_v1140 v1137 v1139
        ite_done hinv28 hG with (eo_ite_true_rep _ hx_1137 h_v1140)
      · ite_branch hbv_1137
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v1141, s25, hinv25, h_v1141⟩ growing hG carrying h_v7 h_v1135 h_v1136 dropping h_a0
        step as ⟨e_v1142, he_v1142⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1142 (by rw [he_v1142]; rfl) h_v1141 h_v7 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1142, s26, hinv26, h_v1142⟩ growing hG carrying h_v1135 h_v1136 dropping h_v1141 h_v7 he_v1142 e_v1142 v1141 v7
        ite_done hinv26 hG with (eo_ite_false_rep _ hx_1137 h_v1142)
      · ite_branch hbv_1137
        ite_stuck hinv24 hG with hx_1137)
    store_step with h_ite_v1143 as ⟨v1143, s25, hinv25, h_v1143⟩ growing hG carrying h_v1135 h_v1136 dropping h_a0 h_ite_v1143 hinv24 s24 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s25 1#u32 (1) (by scalar_tac) hinv25 h64 as ⟨v1144, s26, hinv26, h_v1144⟩ growing hG carrying h_v1135 h_v1136 h_v1143 dropping hinv25 s25
    step as ⟨e_v1145, he_v1145⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1145 (by rw [he_v1145]; rfl) h_v1136 h_v1143 h_v1144 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1145, s27, hinv27, h_v1145⟩ growing hG carrying h_v1135 dropping h_v1136 h_v1143 h_v1144 he_v1145 hinv26 e_v1145 s26 v1136 v1143 v1144
    step as ⟨e_v1146, he_v1146⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v1146 (by rw [he_v1146]; rfl) h_v1135 h_v1145 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1146, s28, hinv28, h_v1146⟩ growing hG carrying dropping h_v1135 h_v1145 he_v1146 hinv27 e_v1146 s27 v1135 v1145
    store_step with ih.eo__24str_5fflatten s28 v1146 _ hinv28 h64 (hG.rem hrem) h_v1146 as ⟨v1147, s29, hinv29, h_v1147⟩ growing hG carrying dropping h_v1146 hinv28 s28 v1146
    ite_done hinv29 hG with (eo_ite_false_rep _ hx_1120 h_v1147)
  · ite_branch hbv_1120
    ite_stuck hinv22 hG with hx_1120

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1166 (n : Nat) (ih : Specs n) (s34 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv34 : s34.Inv) (h64 : Platform64) (hrem : s34.remaining ≤ n) (h_a0 : Represents.rep s34 a0 x_a0) (h_v4 : Represents.rep s34 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_120_eo__24eo_5fprog_5fconcat_5fcprop s34 a0 v4 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_120_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s34
  rcases Store.boolean_value_term h_a0 with ⟨hx_1160, hbv_1160⟩ | ⟨hx_1160, hbv_1160⟩ | ⟨hx_1160, hbv_1160⟩
  · ite_branch hbv_1160
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v1160, s35, hinv35, h_v1160⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v1161, s36, hinv36, h_v1161⟩ growing hG carrying h_v4 h_v1160 dropping
    step as ⟨e_v1162, he_v1162⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s36 e_v1162 (by rw [he_v1162]; rfl) h_v1161 h_v4 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1162, s37, hinv37, h_v1162⟩ growing hG carrying h_v4 h_v1160 dropping h_v1161 he_v1162 e_v1162 v1161
    step as ⟨e_v1163, he_v1163⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s37 e_v1163 (by rw [he_v1163]; rfl) h_v1160 h_v1162 hinv37 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1163, s38, hinv38, h_v1163⟩ growing hG carrying h_v4 dropping h_v1160 h_v1162 he_v1163 hinv37 e_v1163 s37 v1160 v1162
    ite_done hinv38 hG with (eo_ite_true_rep _ hx_1160 h_v1163)
  · ite_branch hbv_1160
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v1164, s35, hinv35, h_v1164⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v1165, he_v1165⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s35 e_v1165 (by rw [he_v1165]; rfl) h_v1164 h_v4 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1165, s36, hinv36, h_v1165⟩ growing hG carrying dropping h_v1164 h_v4 he_v1165 hinv35 e_v1165 s35 v1164
    ite_done hinv36 hG with (eo_ite_false_rep _ hx_1160 h_v1165)
  · ite_branch hbv_1160
    ite_stuck hinv34 hG with hx_1160

set_option maxHeartbeats 3180000 in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1279 (n : Nat) (ih : Specs n) (s41 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv41 : s41.Inv) (h64 : Platform64) (hrem : s41.remaining ≤ n) (h_a0 : Represents.rep s41 a0 x_a0) (h_v4 : Represents.rep s41 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_133_eo__24eo_5fprog_5fconcat_5fcprop s41 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s41.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_133_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s41
  rcases Store.boolean_value_term h_a0 with ⟨hx_1173, hbv_1173⟩ | ⟨hx_1173, hbv_1173⟩ | ⟨hx_1173, hbv_1173⟩
  · ite_branch hbv_1173
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v1173, s42, hinv42, h_v1173⟩ growing hG carrying h_a0 h_v4 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1174, s43, hinv43, h_v1174⟩ growing hG carrying h_a0 h_v4 h_v1173 dropping
    have h_ite_v1223 := (show if_126_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_126_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s43
      rcases Store.boolean_value_term h_a0 with ⟨hx_1175, hbv_1175⟩ | ⟨hx_1175, hbv_1175⟩ | ⟨hx_1175, hbv_1175⟩
      · ite_branch hbv_1175
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1175, s44, hinv44, h_v1175⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping
        have h_ite_v1182 := (show if_121_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_121_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s44
          rcases Store.boolean_value_term h_a0 with ⟨hx_1176, hbv_1176⟩ | ⟨hx_1176, hbv_1176⟩ | ⟨hx_1176, hbv_1176⟩
          · ite_branch hbv_1176
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1176, s45, hinv45, h_v1176⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1177, s46, hinv46, h_v1177⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 h_v1176 dropping
            step as ⟨e_v1178, he_v1178⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1178 (by rw [he_v1178]; rfl) h_v1177 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1178, s47, hinv47, h_v1178⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 h_v1176 dropping h_v1177 he_v1178 e_v1178 v1177
            step as ⟨e_v1179, he_v1179⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1179 (by rw [he_v1179]; rfl) h_v1176 h_v1178 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1179, s48, hinv48, h_v1179⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 dropping h_v1176 h_v1178 he_v1179 e_v1179 v1176 v1178
            ite_done hinv48 hG with (eo_ite_true_rep _ hx_1176 h_v1179)
          · ite_branch hbv_1176
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1180, s45, hinv45, h_v1180⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 dropping
            step as ⟨e_v1181, he_v1181⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1181 (by rw [he_v1181]; rfl) h_v1180 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1181, s46, hinv46, h_v1181⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 dropping h_v1180 he_v1181 e_v1181 v1180
            ite_done hinv46 hG with (eo_ite_false_rep _ hx_1176 h_v1181)
          · ite_branch hbv_1176
            ite_stuck hinv44 hG with hx_1176)
        store_step with h_ite_v1182 as ⟨v1182, s45, hinv45, h_v1182⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 dropping h_ite_v1182
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v1183, s46, hinv46, h_v1183⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1175 h_v1182 dropping
        step as ⟨e_v1184, he_v1184⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1184 (by rw [he_v1184]; rfl) h_v1175 h_v1182 h_v1183 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1184, s47, hinv47, h_v1184⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping h_v1175 h_v1182 h_v1183 he_v1184 e_v1184 v1175 v1182 v1183
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by scalar_tac) hinv47 h64 as ⟨v1185, s48, hinv48, h_v1185⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1186, s49, hinv49, h_v1186⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 dropping
        have h_ite_v1193 := (show if_122_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v4 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_122_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s49
          rcases Store.boolean_value_term h_a0 with ⟨hx_1187, hbv_1187⟩ | ⟨hx_1187, hbv_1187⟩ | ⟨hx_1187, hbv_1187⟩
          · ite_branch hbv_1187
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1187, s50, hinv50, h_v1187⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v1188, s51, hinv51, h_v1188⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1187 dropping
            step as ⟨e_v1189, he_v1189⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v1189 (by rw [he_v1189]; rfl) h_v1188 h_v4 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1189, s52, hinv52, h_v1189⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1187 dropping h_v1188 he_v1189 e_v1189 v1188
            step as ⟨e_v1190, he_v1190⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1190 (by rw [he_v1190]; rfl) h_v1187 h_v1189 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1190, s53, hinv53, h_v1190⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_v1187 h_v1189 he_v1190 e_v1190 v1187 v1189
            ite_done hinv53 hG with (eo_ite_true_rep _ hx_1187 h_v1190)
          · ite_branch hbv_1187
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1191, s50, hinv50, h_v1191⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping
            step as ⟨e_v1192, he_v1192⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1192 (by rw [he_v1192]; rfl) h_v1191 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1192, s51, hinv51, h_v1192⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_v1191 he_v1192 e_v1192 v1191
            ite_done hinv51 hG with (eo_ite_false_rep _ hx_1187 h_v1192)
          · ite_branch hbv_1187
            ite_stuck hinv49 hG with hx_1187)
        store_step with h_ite_v1193 as ⟨v1193, s50, hinv50, h_v1193⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_ite_v1193
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by scalar_tac) hinv50 h64 as ⟨v1194, s51, hinv51, h_v1194⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1193 dropping
        step as ⟨e_v1195, he_v1195⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1195 (by rw [he_v1195]; rfl) h_v1186 h_v1193 h_v1194 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1195, s52, hinv52, h_v1195⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1186 h_v1193 h_v1194 he_v1195 e_v1195 v1186 v1193 v1194
        step as ⟨e_v1196, he_v1196⟩
        store_step with Store.builtin_spec_len s52 e_v1196 (by rw [he_v1196]; rfl) h_v1195 hinv52 h64 as ⟨v1196, s53, hinv53, h_v1196⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1195 he_v1196 e_v1196 v1195
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s53 2#u32 (-2) (by scalar_tac) hinv53 h64 as ⟨v1197, s54, hinv54, h_v1197⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 h_v1196 dropping
        step as ⟨e_v1198, he_v1198⟩
        store_step with Store.builtin_spec_add s54 e_v1198 (by rw [he_v1198]; rfl) h_v1196 h_v1197 hinv54 h64 as ⟨v1198, s55, hinv55, h_v1198⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1196 h_v1197 he_v1198 e_v1198 v1196 v1197
        step as ⟨e_v1199, he_v1199⟩
        store_step with Store.builtin_spec_extract s55 e_v1199 (by rw [he_v1199]; rfl) h_v1184 h_v1185 h_v1198 hinv55 h64 as ⟨v1199, s56, hinv56, h_v1199⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping h_v1184 h_v1185 h_v1198 he_v1199 e_v1199 v1184 v1185 v1198
        ite_done hinv56 hG with (eo_ite_true_rep _ hx_1175 h_v1199)
      · ite_branch hbv_1175
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1200, s44, hinv44, h_v1200⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping
        have h_ite_v1207 := (show if_123_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_123_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s44
          rcases Store.boolean_value_term h_a0 with ⟨hx_1201, hbv_1201⟩ | ⟨hx_1201, hbv_1201⟩ | ⟨hx_1201, hbv_1201⟩
          · ite_branch hbv_1201
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1201, s45, hinv45, h_v1201⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1202, s46, hinv46, h_v1202⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 h_v1201 dropping
            step as ⟨e_v1203, he_v1203⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1203 (by rw [he_v1203]; rfl) h_v1202 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1203, s47, hinv47, h_v1203⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 h_v1201 dropping h_v1202 he_v1203 e_v1203 v1202
            step as ⟨e_v1204, he_v1204⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1204 (by rw [he_v1204]; rfl) h_v1201 h_v1203 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1204, s48, hinv48, h_v1204⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 dropping h_v1201 h_v1203 he_v1204 e_v1204 v1201 v1203
            ite_done hinv48 hG with (eo_ite_true_rep _ hx_1201 h_v1204)
          · ite_branch hbv_1201
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1205, s45, hinv45, h_v1205⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 dropping
            step as ⟨e_v1206, he_v1206⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1206 (by rw [he_v1206]; rfl) h_v1205 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1206, s46, hinv46, h_v1206⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 dropping h_v1205 he_v1206 e_v1206 v1205
            ite_done hinv46 hG with (eo_ite_false_rep _ hx_1201 h_v1206)
          · ite_branch hbv_1201
            ite_stuck hinv44 hG with hx_1201)
        store_step with h_ite_v1207 as ⟨v1207, s45, hinv45, h_v1207⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 dropping h_ite_v1207
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v1208, s46, hinv46, h_v1208⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1200 h_v1207 dropping
        step as ⟨e_v1209, he_v1209⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1209 (by rw [he_v1209]; rfl) h_v1200 h_v1207 h_v1208 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1209, s47, hinv47, h_v1209⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping h_v1200 h_v1207 h_v1208 he_v1209 e_v1209 v1200 v1207 v1208
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s47 1#u32 (1) (by scalar_tac) hinv47 h64 as ⟨v1210, s48, hinv48, h_v1210⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1211, s49, hinv49, h_v1211⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 dropping
        have h_ite_v1218 := (show if_124_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v4 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_124_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s49
          rcases Store.boolean_value_term h_a0 with ⟨hx_1212, hbv_1212⟩ | ⟨hx_1212, hbv_1212⟩ | ⟨hx_1212, hbv_1212⟩
          · ite_branch hbv_1212
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1212, s50, hinv50, h_v1212⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v1213, s51, hinv51, h_v1213⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1212 dropping
            step as ⟨e_v1214, he_v1214⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v1214 (by rw [he_v1214]; rfl) h_v1213 h_v4 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1214, s52, hinv52, h_v1214⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1212 dropping h_v1213 he_v1214 e_v1214 v1213
            step as ⟨e_v1215, he_v1215⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1215 (by rw [he_v1215]; rfl) h_v1212 h_v1214 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1215, s53, hinv53, h_v1215⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_v1212 h_v1214 he_v1215 e_v1215 v1212 v1214
            ite_done hinv53 hG with (eo_ite_true_rep _ hx_1212 h_v1215)
          · ite_branch hbv_1212
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1216, s50, hinv50, h_v1216⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping
            step as ⟨e_v1217, he_v1217⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1217 (by rw [he_v1217]; rfl) h_v1216 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1217, s51, hinv51, h_v1217⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_v1216 he_v1217 e_v1217 v1216
            ite_done hinv51 hG with (eo_ite_false_rep _ hx_1212 h_v1217)
          · ite_branch hbv_1212
            ite_stuck hinv49 hG with hx_1212)
        store_step with h_ite_v1218 as ⟨v1218, s50, hinv50, h_v1218⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_ite_v1218
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by scalar_tac) hinv50 h64 as ⟨v1219, s51, hinv51, h_v1219⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1218 dropping
        step as ⟨e_v1220, he_v1220⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1220 (by rw [he_v1220]; rfl) h_v1211 h_v1218 h_v1219 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1220, s52, hinv52, h_v1220⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 dropping h_v1211 h_v1218 h_v1219 he_v1220 e_v1220 v1211 v1218 v1219
        step as ⟨e_v1221, he_v1221⟩
        store_step with Store.builtin_spec_len s52 e_v1221 (by rw [he_v1221]; rfl) h_v1220 hinv52 h64 as ⟨v1221, s53, hinv53, h_v1221⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 h_v1209 h_v1210 dropping h_v1220 he_v1221 e_v1221 v1220
        step as ⟨e_v1222, he_v1222⟩
        store_step with Store.builtin_spec_extract s53 e_v1222 (by rw [he_v1222]; rfl) h_v1209 h_v1210 h_v1221 hinv53 h64 as ⟨v1222, s54, hinv54, h_v1222⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping h_v1209 h_v1210 h_v1221 he_v1222 e_v1222 v1209 v1210 v1221
        ite_done hinv54 hG with (eo_ite_false_rep _ hx_1175 h_v1222)
      · ite_branch hbv_1175
        ite_stuck hinv43 hG with hx_1175)
    store_step with h_ite_v1223 as ⟨v1223, s44, hinv44, h_v1223⟩ growing hG carrying h_a0 h_v4 h_v1173 h_v1174 dropping h_ite_v1223
    step as ⟨e_v1224, he_v1224⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1224 (by rw [he_v1224]; rfl) h_v1174 h_v1223 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1224, s45, hinv45, h_v1224⟩ growing hG carrying h_a0 h_v4 h_v1173 dropping h_v1174 h_v1223 he_v1224 e_v1224 v1174 v1223
    store_step with ih.eo__24str_5fflatten s45 v1224 _ hinv45 h64 (hG.rem hrem) h_v1224 as ⟨v1225, s46, hinv46, h_v1225⟩ growing hG carrying h_a0 h_v4 h_v1173 dropping h_v1224 v1224
    step as ⟨e_v1226, he_v1226⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1226 (by rw [he_v1226]; rfl) h_v1173 h_v1225 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1226, s47, hinv47, h_v1226⟩ growing hG carrying h_a0 h_v4 dropping h_v1173 h_v1225 he_v1226 e_v1226 v1173 v1225
    ite_done hinv47 hG with (eo_ite_true_rep _ hx_1173 h_v1226)
  · ite_branch hbv_1173
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v1227, s42, hinv42, h_v1227⟩ growing hG carrying h_a0 h_v4 dropping
    have h_ite_v1276 := (show if_132_eo__24eo_5fprog_5fconcat_5fcprop s42 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_132_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s42
      rcases Store.boolean_value_term h_a0 with ⟨hx_1228, hbv_1228⟩ | ⟨hx_1228, hbv_1228⟩ | ⟨hx_1228, hbv_1228⟩
      · ite_branch hbv_1228
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1228, s43, hinv43, h_v1228⟩ growing hG carrying h_a0 h_v4 h_v1227 dropping
        have h_ite_v1235 := (show if_127_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_127_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s43
          rcases Store.boolean_value_term h_a0 with ⟨hx_1229, hbv_1229⟩ | ⟨hx_1229, hbv_1229⟩ | ⟨hx_1229, hbv_1229⟩
          · ite_branch hbv_1229
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1229, s44, hinv44, h_v1229⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1230, s45, hinv45, h_v1230⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 h_v1229 dropping
            step as ⟨e_v1231, he_v1231⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1231 (by rw [he_v1231]; rfl) h_v1230 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1231, s46, hinv46, h_v1231⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 h_v1229 dropping h_v1230 he_v1231 e_v1231 v1230
            step as ⟨e_v1232, he_v1232⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1232 (by rw [he_v1232]; rfl) h_v1229 h_v1231 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1232, s47, hinv47, h_v1232⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 dropping h_v1229 h_v1231 he_v1232 e_v1232 v1229 v1231
            ite_done hinv47 hG with (eo_ite_true_rep _ hx_1229 h_v1232)
          · ite_branch hbv_1229
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1233, s44, hinv44, h_v1233⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 dropping
            step as ⟨e_v1234, he_v1234⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1234 (by rw [he_v1234]; rfl) h_v1233 h_v4 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1234, s45, hinv45, h_v1234⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 dropping h_v1233 he_v1234 e_v1234 v1233
            ite_done hinv45 hG with (eo_ite_false_rep _ hx_1229 h_v1234)
          · ite_branch hbv_1229
            ite_stuck hinv43 hG with hx_1229)
        store_step with h_ite_v1235 as ⟨v1235, s44, hinv44, h_v1235⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 dropping h_ite_v1235
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by scalar_tac) hinv44 h64 as ⟨v1236, s45, hinv45, h_v1236⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1228 h_v1235 dropping
        step as ⟨e_v1237, he_v1237⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s45 e_v1237 (by rw [he_v1237]; rfl) h_v1228 h_v1235 h_v1236 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1237, s46, hinv46, h_v1237⟩ growing hG carrying h_a0 h_v4 h_v1227 dropping h_v1228 h_v1235 h_v1236 he_v1237 e_v1237 v1228 v1235 v1236
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by scalar_tac) hinv46 h64 as ⟨v1238, s47, hinv47, h_v1238⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v1239, s48, hinv48, h_v1239⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 dropping
        have h_ite_v1246 := (show if_128_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v4 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_128_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s48
          rcases Store.boolean_value_term h_a0 with ⟨hx_1240, hbv_1240⟩ | ⟨hx_1240, hbv_1240⟩ | ⟨hx_1240, hbv_1240⟩
          · ite_branch hbv_1240
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1240, s49, hinv49, h_v1240⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1241, s50, hinv50, h_v1241⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 h_v1240 dropping
            step as ⟨e_v1242, he_v1242⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1242 (by rw [he_v1242]; rfl) h_v1241 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1242, s51, hinv51, h_v1242⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 h_v1240 dropping h_v1241 he_v1242 e_v1242 v1241
            step as ⟨e_v1243, he_v1243⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1243 (by rw [he_v1243]; rfl) h_v1240 h_v1242 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1243, s52, hinv52, h_v1243⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_v1240 h_v1242 he_v1243 e_v1243 v1240 v1242
            ite_done hinv52 hG with (eo_ite_true_rep _ hx_1240 h_v1243)
          · ite_branch hbv_1240
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1244, s49, hinv49, h_v1244⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 dropping
            step as ⟨e_v1245, he_v1245⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v1245 (by rw [he_v1245]; rfl) h_v1244 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1245, s50, hinv50, h_v1245⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_v1244 he_v1245 e_v1245 v1244
            ite_done hinv50 hG with (eo_ite_false_rep _ hx_1240 h_v1245)
          · ite_branch hbv_1240
            ite_stuck hinv48 hG with hx_1240)
        store_step with h_ite_v1246 as ⟨v1246, s49, hinv49, h_v1246⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_ite_v1246
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by scalar_tac) hinv49 h64 as ⟨v1247, s50, hinv50, h_v1247⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1239 h_v1246 dropping
        step as ⟨e_v1248, he_v1248⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1248 (by rw [he_v1248]; rfl) h_v1239 h_v1246 h_v1247 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1248, s51, hinv51, h_v1248⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 dropping h_v1239 h_v1246 h_v1247 he_v1248 e_v1248 v1239 v1246 v1247
        step as ⟨e_v1249, he_v1249⟩
        store_step with Store.builtin_spec_len s51 e_v1249 (by rw [he_v1249]; rfl) h_v1248 hinv51 h64 as ⟨v1249, s52, hinv52, h_v1249⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 dropping h_v1248 he_v1249 e_v1249 v1248
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s52 2#u32 (-2) (by scalar_tac) hinv52 h64 as ⟨v1250, s53, hinv53, h_v1250⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 h_v1249 dropping
        step as ⟨e_v1251, he_v1251⟩
        store_step with Store.builtin_spec_add s53 e_v1251 (by rw [he_v1251]; rfl) h_v1249 h_v1250 hinv53 h64 as ⟨v1251, s54, hinv54, h_v1251⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1237 h_v1238 dropping h_v1249 h_v1250 he_v1251 e_v1251 v1249 v1250
        step as ⟨e_v1252, he_v1252⟩
        store_step with Store.builtin_spec_extract s54 e_v1252 (by rw [he_v1252]; rfl) h_v1237 h_v1238 h_v1251 hinv54 h64 as ⟨v1252, s55, hinv55, h_v1252⟩ growing hG carrying h_a0 h_v4 h_v1227 dropping h_v1237 h_v1238 h_v1251 he_v1252 hinv54 e_v1252 s54 v1237 v1238 v1251
        ite_done hinv55 hG with (eo_ite_true_rep _ hx_1228 h_v1252)
      · ite_branch hbv_1228
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1253, s43, hinv43, h_v1253⟩ growing hG carrying h_a0 h_v4 h_v1227 dropping
        have h_ite_v1260 := (show if_129_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_129_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s43
          rcases Store.boolean_value_term h_a0 with ⟨hx_1254, hbv_1254⟩ | ⟨hx_1254, hbv_1254⟩ | ⟨hx_1254, hbv_1254⟩
          · ite_branch hbv_1254
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1254, s44, hinv44, h_v1254⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1255, s45, hinv45, h_v1255⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 h_v1254 dropping
            step as ⟨e_v1256, he_v1256⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1256 (by rw [he_v1256]; rfl) h_v1255 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1256, s46, hinv46, h_v1256⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 h_v1254 dropping h_v1255 he_v1256 e_v1256 v1255
            step as ⟨e_v1257, he_v1257⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1257 (by rw [he_v1257]; rfl) h_v1254 h_v1256 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1257, s47, hinv47, h_v1257⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 dropping h_v1254 h_v1256 he_v1257 e_v1257 v1254 v1256
            ite_done hinv47 hG with (eo_ite_true_rep _ hx_1254 h_v1257)
          · ite_branch hbv_1254
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1258, s44, hinv44, h_v1258⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 dropping
            step as ⟨e_v1259, he_v1259⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1259 (by rw [he_v1259]; rfl) h_v1258 h_v4 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1259, s45, hinv45, h_v1259⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 dropping h_v1258 he_v1259 e_v1259 v1258
            ite_done hinv45 hG with (eo_ite_false_rep _ hx_1254 h_v1259)
          · ite_branch hbv_1254
            ite_stuck hinv43 hG with hx_1254)
        store_step with h_ite_v1260 as ⟨v1260, s44, hinv44, h_v1260⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 dropping h_ite_v1260
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by scalar_tac) hinv44 h64 as ⟨v1261, s45, hinv45, h_v1261⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1253 h_v1260 dropping
        step as ⟨e_v1262, he_v1262⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s45 e_v1262 (by rw [he_v1262]; rfl) h_v1253 h_v1260 h_v1261 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1262, s46, hinv46, h_v1262⟩ growing hG carrying h_a0 h_v4 h_v1227 dropping h_v1253 h_v1260 h_v1261 he_v1262 e_v1262 v1253 v1260 v1261
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s46 1#u32 (1) (by scalar_tac) hinv46 h64 as ⟨v1263, s47, hinv47, h_v1263⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1262 dropping hinv46 s46
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v1264, s48, hinv48, h_v1264⟩ growing hG carrying h_a0 h_v4 h_v1227 h_v1262 h_v1263 dropping hinv47 s47
        have h_ite_v1271 := (show if_130_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v4 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_130_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s48
          rcases Store.boolean_value_term h_a0 with ⟨hx_1265, hbv_1265⟩ | ⟨hx_1265, hbv_1265⟩ | ⟨hx_1265, hbv_1265⟩
          · ite_branch hbv_1265
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1265, s49, hinv49, h_v1265⟩ growing hG carrying h_v4 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_a0
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1266, s50, hinv50, h_v1266⟩ growing hG carrying h_v4 h_v1227 h_v1262 h_v1263 h_v1264 h_v1265 dropping
            step as ⟨e_v1267, he_v1267⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1267 (by rw [he_v1267]; rfl) h_v1266 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1267, s51, hinv51, h_v1267⟩ growing hG carrying h_v4 h_v1227 h_v1262 h_v1263 h_v1264 h_v1265 dropping h_v1266 he_v1267 e_v1267 v1266
            step as ⟨e_v1268, he_v1268⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1268 (by rw [he_v1268]; rfl) h_v1265 h_v1267 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1268, s52, hinv52, h_v1268⟩ growing hG carrying h_v4 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_v1265 h_v1267 he_v1268 e_v1268 v1265 v1267
            ite_done hinv52 hG with (eo_ite_true_rep _ hx_1265 h_v1268)
          · ite_branch hbv_1265
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1269, s49, hinv49, h_v1269⟩ growing hG carrying h_v4 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_a0
            step as ⟨e_v1270, he_v1270⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v1270 (by rw [he_v1270]; rfl) h_v1269 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1270, s50, hinv50, h_v1270⟩ growing hG carrying h_v1227 h_v1262 h_v1263 h_v1264 dropping h_v1269 h_v4 he_v1270 e_v1270 v1269 v4
            ite_done hinv50 hG with (eo_ite_false_rep _ hx_1265 h_v1270)
          · ite_branch hbv_1265
            ite_stuck hinv48 hG with hx_1265)
        store_step with h_ite_v1271 as ⟨v1271, s49, hinv49, h_v1271⟩ growing hG carrying h_v1227 h_v1262 h_v1263 h_v1264 dropping h_a0 h_ite_v1271 hinv48 s48 v4
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by scalar_tac) hinv49 h64 as ⟨v1272, s50, hinv50, h_v1272⟩ growing hG carrying h_v1227 h_v1262 h_v1263 h_v1264 h_v1271 dropping hinv49 s49
        step as ⟨e_v1273, he_v1273⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1273 (by rw [he_v1273]; rfl) h_v1264 h_v1271 h_v1272 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1273, s51, hinv51, h_v1273⟩ growing hG carrying h_v1227 h_v1262 h_v1263 dropping h_v1264 h_v1271 h_v1272 he_v1273 hinv50 e_v1273 s50 v1264 v1271 v1272
        step as ⟨e_v1274, he_v1274⟩
        store_step with Store.builtin_spec_len s51 e_v1274 (by rw [he_v1274]; rfl) h_v1273 hinv51 h64 as ⟨v1274, s52, hinv52, h_v1274⟩ growing hG carrying h_v1227 h_v1262 h_v1263 dropping h_v1273 he_v1274 hinv51 e_v1274 s51 v1273
        step as ⟨e_v1275, he_v1275⟩
        store_step with Store.builtin_spec_extract s52 e_v1275 (by rw [he_v1275]; rfl) h_v1262 h_v1263 h_v1274 hinv52 h64 as ⟨v1275, s53, hinv53, h_v1275⟩ growing hG carrying h_v1227 dropping h_v1262 h_v1263 h_v1274 he_v1275 hinv52 e_v1275 s52 v1262 v1263 v1274
        ite_done hinv53 hG with (eo_ite_false_rep _ hx_1228 h_v1275)
      · ite_branch hbv_1228
        ite_stuck hinv42 hG with hx_1228)
    store_step with h_ite_v1276 as ⟨v1276, s43, hinv43, h_v1276⟩ growing hG carrying h_v1227 dropping h_a0 h_ite_v1276 hinv42 s42 v4
    step as ⟨e_v1277, he_v1277⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v1277 (by rw [he_v1277]; rfl) h_v1227 h_v1276 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1277, s44, hinv44, h_v1277⟩ growing hG carrying dropping h_v1227 h_v1276 he_v1277 hinv43 e_v1277 s43 v1227 v1276
    store_step with ih.eo__24str_5fflatten s44 v1277 _ hinv44 h64 (hG.rem hrem) h_v1277 as ⟨v1278, s45, hinv45, h_v1278⟩ growing hG carrying dropping h_v1277 hinv44 s44 v1277
    ite_done hinv45 hG with (eo_ite_false_rep _ hx_1173 h_v1278)
  · ite_branch hbv_1173
    ite_stuck hinv41 hG with hx_1173

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1308 (n : Nat) (ih : Specs n) (s42 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv42 : s42.Inv) (h64 : Platform64) (hrem : s42.remaining ≤ n) (h_a0 : Represents.rep s42 a0 x_a0) (h_v7 : Represents.rep s42 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_136_eo__24eo_5fprog_5fconcat_5fcprop s42 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_136_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s42
  rcases Store.boolean_value_term h_a0 with ⟨hx_1280, hbv_1280⟩ | ⟨hx_1280, hbv_1280⟩ | ⟨hx_1280, hbv_1280⟩
  · ite_branch hbv_1280
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1280, s43, hinv43, h_v1280⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1281, s44, hinv44, h_v1281⟩ growing hG carrying h_a0 h_v7 h_v1280 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1282, s45, hinv45, h_v1282⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 dropping
    have h_ite_v1289 := (show if_134_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v7 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_134_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s45
      rcases Store.boolean_value_term h_a0 with ⟨hx_1283, hbv_1283⟩ | ⟨hx_1283, hbv_1283⟩ | ⟨hx_1283, hbv_1283⟩
      · ite_branch hbv_1283
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1283, s46, hinv46, h_v1283⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v1284, s47, hinv47, h_v1284⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 h_v1283 dropping
        step as ⟨e_v1285, he_v1285⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v1285 (by rw [he_v1285]; rfl) h_v1284 h_v7 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1285, s48, hinv48, h_v1285⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 h_v1283 dropping h_v1284 he_v1285 e_v1285 v1284
        step as ⟨e_v1286, he_v1286⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v1286 (by rw [he_v1286]; rfl) h_v1283 h_v1285 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1286, s49, hinv49, h_v1286⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 dropping h_v1283 h_v1285 he_v1286 e_v1286 v1283 v1285
        ite_done hinv49 hG with (eo_ite_true_rep _ hx_1283 h_v1286)
      · ite_branch hbv_1283
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1287, s46, hinv46, h_v1287⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 dropping
        step as ⟨e_v1288, he_v1288⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1288 (by rw [he_v1288]; rfl) h_v1287 h_v7 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1288, s47, hinv47, h_v1288⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 dropping h_v1287 he_v1288 e_v1288 v1287
        ite_done hinv47 hG with (eo_ite_false_rep _ hx_1283 h_v1288)
      · ite_branch hbv_1283
        ite_stuck hinv45 hG with hx_1283)
    store_step with h_ite_v1289 as ⟨v1289, s46, hinv46, h_v1289⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 dropping h_ite_v1289
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s46 1#u32 (1) (by scalar_tac) hinv46 h64 as ⟨v1290, s47, hinv47, h_v1290⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 h_v1282 h_v1289 dropping
    step as ⟨e_v1291, he_v1291⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1291 (by rw [he_v1291]; rfl) h_v1282 h_v1289 h_v1290 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1291, s48, hinv48, h_v1291⟩ growing hG carrying h_a0 h_v7 h_v1280 h_v1281 dropping h_v1282 h_v1289 h_v1290 he_v1291 e_v1291 v1282 v1289 v1290
    step as ⟨e_v1292, he_v1292⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v1292 (by rw [he_v1292]; rfl) h_v1281 h_v1291 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1292, s49, hinv49, h_v1292⟩ growing hG carrying h_a0 h_v7 h_v1280 dropping h_v1281 h_v1291 he_v1292 e_v1292 v1281 v1291
    store_step with ih.eo__24str_5fflatten s49 v1292 _ hinv49 h64 (hG.rem hrem) h_v1292 as ⟨v1293, s50, hinv50, h_v1293⟩ growing hG carrying h_a0 h_v7 h_v1280 dropping h_v1292 v1292
    step as ⟨e_v1294, he_v1294⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1294 (by rw [he_v1294]; rfl) h_v1280 h_v1293 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1294, s51, hinv51, h_v1294⟩ growing hG carrying h_a0 h_v7 dropping h_v1280 h_v1293 he_v1294 hinv50 e_v1294 s50 v1280 v1293
    ite_done hinv51 hG with (eo_ite_true_rep _ hx_1280 h_v1294)
  · ite_branch hbv_1280
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v1295, s43, hinv43, h_v1295⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s43 hinv43 h64 as ⟨v1296, s44, hinv44, h_v1296⟩ growing hG carrying h_a0 h_v7 h_v1295 dropping hinv43 s43
    have h_ite_v1303 := (show if_135_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v7 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_135_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s44
      rcases Store.boolean_value_term h_a0 with ⟨hx_1297, hbv_1297⟩ | ⟨hx_1297, hbv_1297⟩ | ⟨hx_1297, hbv_1297⟩
      · ite_branch hbv_1297
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1297, s45, hinv45, h_v1297⟩ growing hG carrying h_v7 h_v1295 h_v1296 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v1298, s46, hinv46, h_v1298⟩ growing hG carrying h_v7 h_v1295 h_v1296 h_v1297 dropping
        step as ⟨e_v1299, he_v1299⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1299 (by rw [he_v1299]; rfl) h_v1298 h_v7 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1299, s47, hinv47, h_v1299⟩ growing hG carrying h_v7 h_v1295 h_v1296 h_v1297 dropping h_v1298 he_v1299 e_v1299 v1298
        step as ⟨e_v1300, he_v1300⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1300 (by rw [he_v1300]; rfl) h_v1297 h_v1299 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1300, s48, hinv48, h_v1300⟩ growing hG carrying h_v7 h_v1295 h_v1296 dropping h_v1297 h_v1299 he_v1300 e_v1300 v1297 v1299
        ite_done hinv48 hG with (eo_ite_true_rep _ hx_1297 h_v1300)
      · ite_branch hbv_1297
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v1301, s45, hinv45, h_v1301⟩ growing hG carrying h_v7 h_v1295 h_v1296 dropping h_a0
        step as ⟨e_v1302, he_v1302⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1302 (by rw [he_v1302]; rfl) h_v1301 h_v7 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1302, s46, hinv46, h_v1302⟩ growing hG carrying h_v1295 h_v1296 dropping h_v1301 h_v7 he_v1302 e_v1302 v1301 v7
        ite_done hinv46 hG with (eo_ite_false_rep _ hx_1297 h_v1302)
      · ite_branch hbv_1297
        ite_stuck hinv44 hG with hx_1297)
    store_step with h_ite_v1303 as ⟨v1303, s45, hinv45, h_v1303⟩ growing hG carrying h_v1295 h_v1296 dropping h_a0 h_ite_v1303 hinv44 s44 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s45 1#u32 (1) (by scalar_tac) hinv45 h64 as ⟨v1304, s46, hinv46, h_v1304⟩ growing hG carrying h_v1295 h_v1296 h_v1303 dropping hinv45 s45
    step as ⟨e_v1305, he_v1305⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1305 (by rw [he_v1305]; rfl) h_v1296 h_v1303 h_v1304 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1305, s47, hinv47, h_v1305⟩ growing hG carrying h_v1295 dropping h_v1296 h_v1303 h_v1304 he_v1305 hinv46 e_v1305 s46 v1296 v1303 v1304
    step as ⟨e_v1306, he_v1306⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v1306 (by rw [he_v1306]; rfl) h_v1295 h_v1305 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1306, s48, hinv48, h_v1306⟩ growing hG carrying dropping h_v1295 h_v1305 he_v1306 hinv47 e_v1306 s47 v1295 v1305
    store_step with ih.eo__24str_5fflatten s48 v1306 _ hinv48 h64 (hG.rem hrem) h_v1306 as ⟨v1307, s49, hinv49, h_v1307⟩ growing hG carrying dropping h_v1306 hinv48 s48 v1306
    ite_done hinv49 hG with (eo_ite_false_rep _ hx_1280 h_v1307)
  · ite_branch hbv_1280
    ite_stuck hinv42 hG with hx_1280

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1327 (n : Nat) (ih : Specs n) (s55 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv55 : s55.Inv) (h64 : Platform64) (hrem : s55.remaining ≤ n) (h_a0 : Represents.rep s55 a0 x_a0) (h_v4 : Represents.rep s55 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_137_eo__24eo_5fprog_5fconcat_5fcprop s55 a0 v4 ⦃ r s' => s'.Inv ∧ s55.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_137_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s55
  rcases Store.boolean_value_term h_a0 with ⟨hx_1321, hbv_1321⟩ | ⟨hx_1321, hbv_1321⟩ | ⟨hx_1321, hbv_1321⟩
  · ite_branch hbv_1321
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s55 hinv55 h64 as ⟨v1321, s56, hinv56, h_v1321⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v1322, s57, hinv57, h_v1322⟩ growing hG carrying h_v4 h_v1321 dropping
    step as ⟨e_v1323, he_v1323⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s57 e_v1323 (by rw [he_v1323]; rfl) h_v1322 h_v4 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1323, s58, hinv58, h_v1323⟩ growing hG carrying h_v4 h_v1321 dropping h_v1322 he_v1323 e_v1323 v1322
    step as ⟨e_v1324, he_v1324⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s58 e_v1324 (by rw [he_v1324]; rfl) h_v1321 h_v1323 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1324, s59, hinv59, h_v1324⟩ growing hG carrying h_v4 dropping h_v1321 h_v1323 he_v1324 hinv58 e_v1324 s58 v1321 v1323
    ite_done hinv59 hG with (eo_ite_true_rep _ hx_1321 h_v1324)
  · ite_branch hbv_1321
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s55 hinv55 h64 as ⟨v1325, s56, hinv56, h_v1325⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v1326, he_v1326⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s56 e_v1326 (by rw [he_v1326]; rfl) h_v1325 h_v4 hinv56 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1326, s57, hinv57, h_v1326⟩ growing hG carrying dropping h_v1325 h_v4 he_v1326 hinv56 e_v1326 s56 v1325
    ite_done hinv57 hG with (eo_ite_false_rep _ hx_1321 h_v1326)
  · ite_branch hbv_1321
    ite_stuck hinv55 hG with hx_1321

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
        store_step with Store.literal_int_u32_spec s66 0#u32 (0) (by scalar_tac) hinv66 h64 as ⟨v1344, s67, hinv67, h_v1344⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1336 h_v1343 dropping
        step as ⟨e_v1345, he_v1345⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1345 (by rw [he_v1345]; rfl) h_v1336 h_v1343 h_v1344 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1345, s68, hinv68, h_v1345⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_v1336 h_v1343 h_v1344 he_v1345 e_v1345 v1336 v1343 v1344
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s68 0#u32 (0) (by scalar_tac) hinv68 h64 as ⟨v1346, s69, hinv69, h_v1346⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 dropping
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
        store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by scalar_tac) hinv71 h64 as ⟨v1355, s72, hinv72, h_v1355⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1354 dropping
        step as ⟨e_v1356, he_v1356⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1356 (by rw [he_v1356]; rfl) h_v1347 h_v1354 h_v1355 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1356, s73, hinv73, h_v1356⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1347 h_v1354 h_v1355 he_v1356 e_v1356 v1347 v1354 v1355
        step as ⟨e_v1357, he_v1357⟩
        store_step with Store.builtin_spec_len s73 e_v1357 (by rw [he_v1357]; rfl) h_v1356 hinv73 h64 as ⟨v1357, s74, hinv74, h_v1357⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1356 he_v1357 e_v1357 v1356
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s74 2#u32 (-2) (by scalar_tac) hinv74 h64 as ⟨v1358, s75, hinv75, h_v1358⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1345 h_v1346 h_v1357 dropping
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
        store_step with Store.literal_int_u32_spec s66 0#u32 (0) (by scalar_tac) hinv66 h64 as ⟨v1369, s67, hinv67, h_v1369⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1361 h_v1368 dropping
        step as ⟨e_v1370, he_v1370⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1370 (by rw [he_v1370]; rfl) h_v1361 h_v1368 h_v1369 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1370, s68, hinv68, h_v1370⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 dropping h_v1361 h_v1368 h_v1369 he_v1370 e_v1370 v1361 v1368 v1369
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s68 1#u32 (1) (by scalar_tac) hinv68 h64 as ⟨v1371, s69, hinv69, h_v1371⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 dropping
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
        store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by scalar_tac) hinv71 h64 as ⟨v1380, s72, hinv72, h_v1380⟩ growing hG carrying h_a0 h_v4 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1379 dropping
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
        store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by scalar_tac) hinv65 h64 as ⟨v1397, s66, hinv66, h_v1397⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1389 h_v1396 dropping
        step as ⟨e_v1398, he_v1398⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v1398 (by rw [he_v1398]; rfl) h_v1389 h_v1396 h_v1397 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1398, s67, hinv67, h_v1398⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping h_v1389 h_v1396 h_v1397 he_v1398 e_v1398 v1389 v1396 v1397
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s67 0#u32 (0) (by scalar_tac) hinv67 h64 as ⟨v1399, s68, hinv68, h_v1399⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 dropping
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
        store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by scalar_tac) hinv70 h64 as ⟨v1408, s71, hinv71, h_v1408⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1400 h_v1407 dropping
        step as ⟨e_v1409, he_v1409⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1409 (by rw [he_v1409]; rfl) h_v1400 h_v1407 h_v1408 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1409, s72, hinv72, h_v1409⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 dropping h_v1400 h_v1407 h_v1408 he_v1409 e_v1409 v1400 v1407 v1408
        step as ⟨e_v1410, he_v1410⟩
        store_step with Store.builtin_spec_len s72 e_v1410 (by rw [he_v1410]; rfl) h_v1409 hinv72 h64 as ⟨v1410, s73, hinv73, h_v1410⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 dropping h_v1409 he_v1410 e_v1410 v1409
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s73 2#u32 (-2) (by scalar_tac) hinv73 h64 as ⟨v1411, s74, hinv74, h_v1411⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1398 h_v1399 h_v1410 dropping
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
        store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by scalar_tac) hinv65 h64 as ⟨v1422, s66, hinv66, h_v1422⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1414 h_v1421 dropping
        step as ⟨e_v1423, he_v1423⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v1423 (by rw [he_v1423]; rfl) h_v1414 h_v1421 h_v1422 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1423, s67, hinv67, h_v1423⟩ growing hG carrying h_a0 h_v4 h_v1388 dropping h_v1414 h_v1421 h_v1422 he_v1423 e_v1423 v1414 v1421 v1422
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by scalar_tac) hinv67 h64 as ⟨v1424, s68, hinv68, h_v1424⟩ growing hG carrying h_a0 h_v4 h_v1388 h_v1423 dropping hinv67 s67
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
        store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by scalar_tac) hinv70 h64 as ⟨v1433, s71, hinv71, h_v1433⟩ growing hG carrying h_v1388 h_v1423 h_v1424 h_v1425 h_v1432 dropping hinv70 s70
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

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1469 (n : Nat) (ih : Specs n) (s63 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv63 : s63.Inv) (h64 : Platform64) (hrem : s63.remaining ≤ n) (h_a0 : Represents.rep s63 a0 x_a0) (h_v7 : Represents.rep s63 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_153_eo__24eo_5fprog_5fconcat_5fcprop s63 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s63.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_153_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s63
  rcases Store.boolean_value_term h_a0 with ⟨hx_1441, hbv_1441⟩ | ⟨hx_1441, hbv_1441⟩ | ⟨hx_1441, hbv_1441⟩
  · ite_branch hbv_1441
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1441, s64, hinv64, h_v1441⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1442, s65, hinv65, h_v1442⟩ growing hG carrying h_a0 h_v7 h_v1441 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1443, s66, hinv66, h_v1443⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 dropping
    have h_ite_v1450 := (show if_151_eo__24eo_5fprog_5fconcat_5fcprop s66 a0 v7 ⦃ r s' => s'.Inv ∧ s66.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_151_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s66
      rcases Store.boolean_value_term h_a0 with ⟨hx_1444, hbv_1444⟩ | ⟨hx_1444, hbv_1444⟩ | ⟨hx_1444, hbv_1444⟩
      · ite_branch hbv_1444
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1444, s67, hinv67, h_v1444⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v1445, s68, hinv68, h_v1445⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 h_v1444 dropping
        step as ⟨e_v1446, he_v1446⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v1446 (by rw [he_v1446]; rfl) h_v1445 h_v7 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1446, s69, hinv69, h_v1446⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 h_v1444 dropping h_v1445 he_v1446 e_v1446 v1445
        step as ⟨e_v1447, he_v1447⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s69 e_v1447 (by rw [he_v1447]; rfl) h_v1444 h_v1446 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1447, s70, hinv70, h_v1447⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 dropping h_v1444 h_v1446 he_v1447 e_v1447 v1444 v1446
        ite_done hinv70 hG with (eo_ite_true_rep _ hx_1444 h_v1447)
      · ite_branch hbv_1444
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1448, s67, hinv67, h_v1448⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 dropping
        step as ⟨e_v1449, he_v1449⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1449 (by rw [he_v1449]; rfl) h_v1448 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1449, s68, hinv68, h_v1449⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 dropping h_v1448 he_v1449 e_v1449 v1448
        ite_done hinv68 hG with (eo_ite_false_rep _ hx_1444 h_v1449)
      · ite_branch hbv_1444
        ite_stuck hinv66 hG with hx_1444)
    store_step with h_ite_v1450 as ⟨v1450, s67, hinv67, h_v1450⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 dropping h_ite_v1450
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by scalar_tac) hinv67 h64 as ⟨v1451, s68, hinv68, h_v1451⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 h_v1443 h_v1450 dropping
    step as ⟨e_v1452, he_v1452⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1452 (by rw [he_v1452]; rfl) h_v1443 h_v1450 h_v1451 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1452, s69, hinv69, h_v1452⟩ growing hG carrying h_a0 h_v7 h_v1441 h_v1442 dropping h_v1443 h_v1450 h_v1451 he_v1452 e_v1452 v1443 v1450 v1451
    step as ⟨e_v1453, he_v1453⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s69 e_v1453 (by rw [he_v1453]; rfl) h_v1442 h_v1452 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1453, s70, hinv70, h_v1453⟩ growing hG carrying h_a0 h_v7 h_v1441 dropping h_v1442 h_v1452 he_v1453 e_v1453 v1442 v1452
    store_step with ih.eo__24str_5fflatten s70 v1453 _ hinv70 h64 (hG.rem hrem) h_v1453 as ⟨v1454, s71, hinv71, h_v1454⟩ growing hG carrying h_a0 h_v7 h_v1441 dropping h_v1453 v1453
    step as ⟨e_v1455, he_v1455⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1455 (by rw [he_v1455]; rfl) h_v1441 h_v1454 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1455, s72, hinv72, h_v1455⟩ growing hG carrying h_a0 h_v7 dropping h_v1441 h_v1454 he_v1455 hinv71 e_v1455 s71 v1441 v1454
    ite_done hinv72 hG with (eo_ite_true_rep _ hx_1441 h_v1455)
  · ite_branch hbv_1441
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v1456, s64, hinv64, h_v1456⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s64 hinv64 h64 as ⟨v1457, s65, hinv65, h_v1457⟩ growing hG carrying h_a0 h_v7 h_v1456 dropping hinv64 s64
    have h_ite_v1464 := (show if_152_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v7 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_152_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s65
      rcases Store.boolean_value_term h_a0 with ⟨hx_1458, hbv_1458⟩ | ⟨hx_1458, hbv_1458⟩ | ⟨hx_1458, hbv_1458⟩
      · ite_branch hbv_1458
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1458, s66, hinv66, h_v1458⟩ growing hG carrying h_v7 h_v1456 h_v1457 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s66 hinv66 h64 as ⟨v1459, s67, hinv67, h_v1459⟩ growing hG carrying h_v7 h_v1456 h_v1457 h_v1458 dropping
        step as ⟨e_v1460, he_v1460⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1460 (by rw [he_v1460]; rfl) h_v1459 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1460, s68, hinv68, h_v1460⟩ growing hG carrying h_v7 h_v1456 h_v1457 h_v1458 dropping h_v1459 he_v1460 e_v1460 v1459
        step as ⟨e_v1461, he_v1461⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1461 (by rw [he_v1461]; rfl) h_v1458 h_v1460 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1461, s69, hinv69, h_v1461⟩ growing hG carrying h_v7 h_v1456 h_v1457 dropping h_v1458 h_v1460 he_v1461 e_v1461 v1458 v1460
        ite_done hinv69 hG with (eo_ite_true_rep _ hx_1458 h_v1461)
      · ite_branch hbv_1458
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s65 hinv65 h64 as ⟨v1462, s66, hinv66, h_v1462⟩ growing hG carrying h_v7 h_v1456 h_v1457 dropping h_a0
        step as ⟨e_v1463, he_v1463⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1463 (by rw [he_v1463]; rfl) h_v1462 h_v7 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1463, s67, hinv67, h_v1463⟩ growing hG carrying h_v1456 h_v1457 dropping h_v1462 h_v7 he_v1463 e_v1463 v1462 v7
        ite_done hinv67 hG with (eo_ite_false_rep _ hx_1458 h_v1463)
      · ite_branch hbv_1458
        ite_stuck hinv65 hG with hx_1458)
    store_step with h_ite_v1464 as ⟨v1464, s66, hinv66, h_v1464⟩ growing hG carrying h_v1456 h_v1457 dropping h_a0 h_ite_v1464 hinv65 s65 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s66 1#u32 (1) (by scalar_tac) hinv66 h64 as ⟨v1465, s67, hinv67, h_v1465⟩ growing hG carrying h_v1456 h_v1457 h_v1464 dropping hinv66 s66
    step as ⟨e_v1466, he_v1466⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1466 (by rw [he_v1466]; rfl) h_v1457 h_v1464 h_v1465 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1466, s68, hinv68, h_v1466⟩ growing hG carrying h_v1456 dropping h_v1457 h_v1464 h_v1465 he_v1466 hinv67 e_v1466 s67 v1457 v1464 v1465
    step as ⟨e_v1467, he_v1467⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v1467 (by rw [he_v1467]; rfl) h_v1456 h_v1466 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1467, s69, hinv69, h_v1467⟩ growing hG carrying dropping h_v1456 h_v1466 he_v1467 hinv68 e_v1467 s68 v1456 v1466
    store_step with ih.eo__24str_5fflatten s69 v1467 _ hinv69 h64 (hG.rem hrem) h_v1467 as ⟨v1468, s70, hinv70, h_v1468⟩ growing hG carrying dropping h_v1467 hinv69 s69 v1467
    ite_done hinv70 hG with (eo_ite_false_rep _ hx_1441 h_v1468)
  · ite_branch hbv_1441
    ite_stuck hinv63 hG with hx_1441

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1487 (n : Nat) (ih : Specs n) (s75 : Store) (a0 v4 : Term) {x_a0 x_v4 : Eo.Term}
    (hinv75 : s75.Inv) (h64 : Platform64) (hrem : s75.remaining ≤ n) (h_a0 : Represents.rep s75 a0 x_a0) (h_v4 : Represents.rep s75 v4 x_v4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) :
    if_154_eo__24eo_5fprog_5fconcat_5fcprop s75 a0 v4 ⦃ r s' => s'.Inv ∧ s75.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_154_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s75
  rcases Store.boolean_value_term h_a0 with ⟨hx_1481, hbv_1481⟩ | ⟨hx_1481, hbv_1481⟩ | ⟨hx_1481, hbv_1481⟩
  · ite_branch hbv_1481
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v1481, s76, hinv76, h_v1481⟩ growing hG carrying h_v4 dropping h_a0
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s76 hinv76 h64 as ⟨v1482, s77, hinv77, h_v1482⟩ growing hG carrying h_v4 h_v1481 dropping
    step as ⟨e_v1483, he_v1483⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s77 e_v1483 (by rw [he_v1483]; rfl) h_v1482 h_v4 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1483, s78, hinv78, h_v1483⟩ growing hG carrying h_v4 h_v1481 dropping h_v1482 he_v1483 e_v1483 v1482
    step as ⟨e_v1484, he_v1484⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s78 e_v1484 (by rw [he_v1484]; rfl) h_v1481 h_v1483 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1484, s79, hinv79, h_v1484⟩ growing hG carrying h_v4 dropping h_v1481 h_v1483 he_v1484 hinv78 e_v1484 s78 v1481 v1483
    ite_done hinv79 hG with (eo_ite_true_rep _ hx_1481 h_v1484)
  · ite_branch hbv_1481
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s75 hinv75 h64 as ⟨v1485, s76, hinv76, h_v1485⟩ growing hG carrying h_v4 dropping h_a0
    step as ⟨e_v1486, he_v1486⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v1486 (by rw [he_v1486]; rfl) h_v1485 h_v4 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1486, s77, hinv77, h_v1486⟩ growing hG carrying dropping h_v1485 h_v4 he_v1486 hinv76 e_v1486 s76 v1485
    ite_done hinv77 hG with (eo_ite_false_rep _ hx_1481 h_v1486)
  · ite_branch hbv_1481
    ite_stuck hinv75 hG with hx_1481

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
        store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v1504, s87, hinv87, h_v1504⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1496 h_v1503 dropping
        step as ⟨e_v1505, he_v1505⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1505 (by rw [he_v1505]; rfl) h_v1496 h_v1503 h_v1504 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1505, s88, hinv88, h_v1505⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_v1496 h_v1503 h_v1504 he_v1505 e_v1505 v1496 v1503 v1504
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s88 0#u32 (0) (by scalar_tac) hinv88 h64 as ⟨v1506, s89, hinv89, h_v1506⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 dropping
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
        store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by scalar_tac) hinv91 h64 as ⟨v1515, s92, hinv92, h_v1515⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1514 dropping
        step as ⟨e_v1516, he_v1516⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1516 (by rw [he_v1516]; rfl) h_v1507 h_v1514 h_v1515 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1516, s93, hinv93, h_v1516⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1507 h_v1514 h_v1515 he_v1516 e_v1516 v1507 v1514 v1515
        step as ⟨e_v1517, he_v1517⟩
        store_step with Store.builtin_spec_len s93 e_v1517 (by rw [he_v1517]; rfl) h_v1516 hinv93 h64 as ⟨v1517, s94, hinv94, h_v1517⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1516 he_v1517 e_v1517 v1516
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s94 2#u32 (-2) (by scalar_tac) hinv94 h64 as ⟨v1518, s95, hinv95, h_v1518⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1505 h_v1506 h_v1517 dropping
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
        store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v1529, s87, hinv87, h_v1529⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1521 h_v1528 dropping
        step as ⟨e_v1530, he_v1530⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1530 (by rw [he_v1530]; rfl) h_v1521 h_v1528 h_v1529 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1530, s88, hinv88, h_v1530⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 dropping h_v1521 h_v1528 h_v1529 he_v1530 e_v1530 v1521 v1528 v1529
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s88 1#u32 (1) (by scalar_tac) hinv88 h64 as ⟨v1531, s89, hinv89, h_v1531⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 dropping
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
        store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by scalar_tac) hinv91 h64 as ⟨v1540, s92, hinv92, h_v1540⟩ growing hG carrying h_a0 h_v4 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1539 dropping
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
        store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v1557, s86, hinv86, h_v1557⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1549 h_v1556 dropping
        step as ⟨e_v1558, he_v1558⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v1558 (by rw [he_v1558]; rfl) h_v1549 h_v1556 h_v1557 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1558, s87, hinv87, h_v1558⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping h_v1549 h_v1556 h_v1557 he_v1558 e_v1558 v1549 v1556 v1557
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s87 0#u32 (0) (by scalar_tac) hinv87 h64 as ⟨v1559, s88, hinv88, h_v1559⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 dropping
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
        store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by scalar_tac) hinv90 h64 as ⟨v1568, s91, hinv91, h_v1568⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1560 h_v1567 dropping
        step as ⟨e_v1569, he_v1569⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1569 (by rw [he_v1569]; rfl) h_v1560 h_v1567 h_v1568 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1569, s92, hinv92, h_v1569⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 dropping h_v1560 h_v1567 h_v1568 he_v1569 e_v1569 v1560 v1567 v1568
        step as ⟨e_v1570, he_v1570⟩
        store_step with Store.builtin_spec_len s92 e_v1570 (by rw [he_v1570]; rfl) h_v1569 hinv92 h64 as ⟨v1570, s93, hinv93, h_v1570⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 dropping h_v1569 he_v1570 e_v1570 v1569
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s93 2#u32 (-2) (by scalar_tac) hinv93 h64 as ⟨v1571, s94, hinv94, h_v1571⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1558 h_v1559 h_v1570 dropping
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
        store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v1582, s86, hinv86, h_v1582⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1574 h_v1581 dropping
        step as ⟨e_v1583, he_v1583⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v1583 (by rw [he_v1583]; rfl) h_v1574 h_v1581 h_v1582 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1583, s87, hinv87, h_v1583⟩ growing hG carrying h_a0 h_v4 h_v1548 dropping h_v1574 h_v1581 h_v1582 he_v1583 e_v1583 v1574 v1581 v1582
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s87 1#u32 (1) (by scalar_tac) hinv87 h64 as ⟨v1584, s88, hinv88, h_v1584⟩ growing hG carrying h_a0 h_v4 h_v1548 h_v1583 dropping hinv87 s87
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
        store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by scalar_tac) hinv90 h64 as ⟨v1593, s91, hinv91, h_v1593⟩ growing hG carrying h_v1548 h_v1583 h_v1584 h_v1585 h_v1592 dropping hinv90 s90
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

/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1629 (n : Nat) (ih : Specs n) (s83 : Store) (a0 v7 : Term) {x_a0 x_v7 : Eo.Term}
    (hinv83 : s83.Inv) (h64 : Platform64) (hrem : s83.remaining ≤ n) (h_a0 : Represents.rep s83 a0 x_a0) (h_v7 : Represents.rep s83 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_170_eo__24eo_5fprog_5fconcat_5fcprop s83 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s83.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_170_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s83
  rcases Store.boolean_value_term h_a0 with ⟨hx_1601, hbv_1601⟩ | ⟨hx_1601, hbv_1601⟩ | ⟨hx_1601, hbv_1601⟩
  · ite_branch hbv_1601
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1601, s84, hinv84, h_v1601⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1602, s85, hinv85, h_v1602⟩ growing hG carrying h_a0 h_v7 h_v1601 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1603, s86, hinv86, h_v1603⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 dropping
    have h_ite_v1610 := (show if_168_eo__24eo_5fprog_5fconcat_5fcprop s86 a0 v7 ⦃ r s' => s'.Inv ∧ s86.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_168_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s86
      rcases Store.boolean_value_term h_a0 with ⟨hx_1604, hbv_1604⟩ | ⟨hx_1604, hbv_1604⟩ | ⟨hx_1604, hbv_1604⟩
      · ite_branch hbv_1604
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1604, s87, hinv87, h_v1604⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s87 hinv87 h64 as ⟨v1605, s88, hinv88, h_v1605⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 h_v1604 dropping
        step as ⟨e_v1606, he_v1606⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s88 e_v1606 (by rw [he_v1606]; rfl) h_v1605 h_v7 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1606, s89, hinv89, h_v1606⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 h_v1604 dropping h_v1605 he_v1606 e_v1606 v1605
        step as ⟨e_v1607, he_v1607⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s89 e_v1607 (by rw [he_v1607]; rfl) h_v1604 h_v1606 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1607, s90, hinv90, h_v1607⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 dropping h_v1604 h_v1606 he_v1607 e_v1607 v1604 v1606
        ite_done hinv90 hG with (eo_ite_true_rep _ hx_1604 h_v1607)
      · ite_branch hbv_1604
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1608, s87, hinv87, h_v1608⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 dropping
        step as ⟨e_v1609, he_v1609⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1609 (by rw [he_v1609]; rfl) h_v1608 h_v7 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1609, s88, hinv88, h_v1609⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 dropping h_v1608 he_v1609 e_v1609 v1608
        ite_done hinv88 hG with (eo_ite_false_rep _ hx_1604 h_v1609)
      · ite_branch hbv_1604
        ite_stuck hinv86 hG with hx_1604)
    store_step with h_ite_v1610 as ⟨v1610, s87, hinv87, h_v1610⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 dropping h_ite_v1610
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s87 1#u32 (1) (by scalar_tac) hinv87 h64 as ⟨v1611, s88, hinv88, h_v1611⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 h_v1603 h_v1610 dropping
    step as ⟨e_v1612, he_v1612⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1612 (by rw [he_v1612]; rfl) h_v1603 h_v1610 h_v1611 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1612, s89, hinv89, h_v1612⟩ growing hG carrying h_a0 h_v7 h_v1601 h_v1602 dropping h_v1603 h_v1610 h_v1611 he_v1612 e_v1612 v1603 v1610 v1611
    step as ⟨e_v1613, he_v1613⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s89 e_v1613 (by rw [he_v1613]; rfl) h_v1602 h_v1612 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1613, s90, hinv90, h_v1613⟩ growing hG carrying h_a0 h_v7 h_v1601 dropping h_v1602 h_v1612 he_v1613 e_v1613 v1602 v1612
    store_step with ih.eo__24str_5fflatten s90 v1613 _ hinv90 h64 (hG.rem hrem) h_v1613 as ⟨v1614, s91, hinv91, h_v1614⟩ growing hG carrying h_a0 h_v7 h_v1601 dropping h_v1613 v1613
    step as ⟨e_v1615, he_v1615⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1615 (by rw [he_v1615]; rfl) h_v1601 h_v1614 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1615, s92, hinv92, h_v1615⟩ growing hG carrying h_a0 h_v7 dropping h_v1601 h_v1614 he_v1615 hinv91 e_v1615 s91 v1601 v1614
    ite_done hinv92 hG with (eo_ite_true_rep _ hx_1601 h_v1615)
  · ite_branch hbv_1601
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v1616, s84, hinv84, h_v1616⟩ growing hG carrying h_a0 h_v7 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v1617, s85, hinv85, h_v1617⟩ growing hG carrying h_a0 h_v7 h_v1616 dropping hinv84 s84
    have h_ite_v1624 := (show if_169_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v7 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_169_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s85
      rcases Store.boolean_value_term h_a0 with ⟨hx_1618, hbv_1618⟩ | ⟨hx_1618, hbv_1618⟩ | ⟨hx_1618, hbv_1618⟩
      · ite_branch hbv_1618
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1618, s86, hinv86, h_v1618⟩ growing hG carrying h_v7 h_v1616 h_v1617 dropping h_a0
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s86 hinv86 h64 as ⟨v1619, s87, hinv87, h_v1619⟩ growing hG carrying h_v7 h_v1616 h_v1617 h_v1618 dropping
        step as ⟨e_v1620, he_v1620⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1620 (by rw [he_v1620]; rfl) h_v1619 h_v7 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1620, s88, hinv88, h_v1620⟩ growing hG carrying h_v7 h_v1616 h_v1617 h_v1618 dropping h_v1619 he_v1620 e_v1620 v1619
        step as ⟨e_v1621, he_v1621⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1621 (by rw [he_v1621]; rfl) h_v1618 h_v1620 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1621, s89, hinv89, h_v1621⟩ growing hG carrying h_v7 h_v1616 h_v1617 dropping h_v1618 h_v1620 he_v1621 e_v1621 v1618 v1620
        ite_done hinv89 hG with (eo_ite_true_rep _ hx_1618 h_v1621)
      · ite_branch hbv_1618
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v1622, s86, hinv86, h_v1622⟩ growing hG carrying h_v7 h_v1616 h_v1617 dropping h_a0
        step as ⟨e_v1623, he_v1623⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1623 (by rw [he_v1623]; rfl) h_v1622 h_v7 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1623, s87, hinv87, h_v1623⟩ growing hG carrying h_v1616 h_v1617 dropping h_v1622 h_v7 he_v1623 e_v1623 v1622 v7
        ite_done hinv87 hG with (eo_ite_false_rep _ hx_1618 h_v1623)
      · ite_branch hbv_1618
        ite_stuck hinv85 hG with hx_1618)
    store_step with h_ite_v1624 as ⟨v1624, s86, hinv86, h_v1624⟩ growing hG carrying h_v1616 h_v1617 dropping h_a0 h_ite_v1624 hinv85 s85 v7
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s86 1#u32 (1) (by scalar_tac) hinv86 h64 as ⟨v1625, s87, hinv87, h_v1625⟩ growing hG carrying h_v1616 h_v1617 h_v1624 dropping hinv86 s86
    step as ⟨e_v1626, he_v1626⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1626 (by rw [he_v1626]; rfl) h_v1617 h_v1624 h_v1625 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1626, s88, hinv88, h_v1626⟩ growing hG carrying h_v1616 dropping h_v1617 h_v1624 h_v1625 he_v1626 hinv87 e_v1626 s87 v1617 v1624 v1625
    step as ⟨e_v1627, he_v1627⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s88 e_v1627 (by rw [he_v1627]; rfl) h_v1616 h_v1626 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1627, s89, hinv89, h_v1627⟩ growing hG carrying dropping h_v1616 h_v1626 he_v1627 hinv88 e_v1627 s88 v1616 v1626
    store_step with ih.eo__24str_5fflatten s89 v1627 _ hinv89 h64 (hG.rem hrem) h_v1627 as ⟨v1628, s90, hinv90, h_v1628⟩ growing hG carrying dropping h_v1627 hinv89 s89 v1627
    ite_done hinv90 hG with (eo_ite_false_rep _ hx_1601 h_v1628)
  · ite_branch hbv_1601
    ite_stuck hinv83 hG with hx_1601

set_option maxHeartbeats 5940000 in
set_option linter.internalConstructors false in
/-- A statement of case 0 of `$eo_prog_concat_cprop`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1637 (n : Nat) (ih : Specs n) (s11 : Store) (a0 v24 v4 v7 : Term) {x_a0 x_v24 x_v4 x_v7 : Eo.Term}
    (hinv11 : s11.Inv) (h64 : Platform64) (hrem : s11.remaining ≤ n) (h_a0 : Represents.rep s11 a0 x_a0) (h_v24 : Represents.rep s11 v24 x_v24) (h_v4 : Represents.rep s11 v4 x_v4) (h_v7 : Represents.rep s11 v7 x_v7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v24 : x_v24 ≠ Eo.Term.Stuck) (hn_v4 : x_v4 ≠ Eo.Term.Stuck) (hn_v7 : x_v7 ≠ Eo.Term.Stuck) :
    if_186_eo__24eo_5fprog_5fconcat_5fcprop s11 a0 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_a0 (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.Term.Numeral (0))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))))))))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp._at_purify) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) x_v24) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))))))) (Eo.__eo_mk_apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) x_v24)) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_len) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))))))))))) (__eo_nil (Eo.Term.UOp Eo.UserOp.str_concat) (__eo_typeof (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_substr) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (0))) (Eo.__eo_add (Eo.Term.Numeral (1)) (__str_overlap_rec (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (0)) (Eo.__eo_add (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0)))) (Eo.Term.Numeral (-2)))) (Eo.__eo_extract (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))) (Eo.Term.Numeral (1)) (Eo.__eo_len (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v4)) (Eo.Term.Numeral (0))))))))) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1)))))) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_nth (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite x_a0 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_v7)) (Eo.Term.Numeral (1))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_186_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s11
  rcases Store.boolean_value_term h_a0 with ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩
  · ite_branch hbv_39
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping
    store_step with CtorSpec.eo__40purify.constant s12 hinv12 h64 as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 dropping
    store_step with CtorSpec.eo_str_2esubstr.constant s13 hinv13 h64 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 dropping
    store_step with Store.apply_rep s14 v41 v24 _ _ hinv14 h64 h_v41 h_v24 (by ns_tac) (by ns_tac) as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 dropping h_v41 v41
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v42 dropping
    store_step with Store.apply_rep s16 v42 v43 _ _ hinv16 h64 h_v42 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 dropping h_v42 h_v43 v42 v43
    store_step with CtorSpec.eo__2d.constant s17 hinv17 h64 as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 dropping
    store_step with CtorSpec.eo_str_2elen.constant s18 hinv18 h64 as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v45 dropping
    store_step with Store.apply_rep s19 v46 v24 _ _ hinv19 h64 h_v46 h_v24 (by ns_tac) (by ns_tac) as ⟨v47, s20, hinv20, h_v47⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v45 dropping h_v46 v46
    store_step with Store.apply_rep s20 v45 v47 _ _ hinv20 h64 h_v45 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s21, hinv21, h_v48⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 dropping h_v45 h_v47 v45 v47
    store_step with CtorSpec.eo_str_2elen.constant s21 hinv21 h64 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 dropping
    store_step with CtorSpec.eo_str_2esubstr.constant s22 hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 dropping
    have h_ite_v58 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v58 n ih s24 a0 v4 hinv24 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v58 as ⟨v58, s25, hinv25, h_v58⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_ite_v58
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v59, s26, hinv26, h_v59⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v58 dropping
    step as ⟨e_v60, he_v60⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v60 (by rw [he_v60]; rfl) h_v51 h_v58 h_v59 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v60, s27, hinv27, h_v60⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 dropping h_v51 h_v58 h_v59 he_v60 e_v60 v51 v58 v59
    store_step with Store.apply_mk_rep s27 v50 v60 _ _ hinv27 h64 h_v50 h_v60 as ⟨v61, s28, hinv28, h_v61⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v50 h_v60 v50 v60
    store_step with CtorSpec.eo__2d.constant s28 hinv28 h64 as ⟨v62, s29, hinv29, h_v62⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping
    store_step with CtorSpec.eo_str_2elen.constant s29 hinv29 h64 as ⟨v63, s30, hinv30, h_v63⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s30 hinv30 h64 as ⟨v64, s31, hinv31, h_v64⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 dropping
    have h_ite_v71 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v71 n ih s31 a0 v4 hinv31 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v71 as ⟨v71, s32, hinv32, h_v71⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_ite_v71
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by scalar_tac) hinv32 h64 as ⟨v72, s33, hinv33, h_v72⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v71 dropping
    step as ⟨e_v73, he_v73⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s33 e_v73 (by rw [he_v73]; rfl) h_v64 h_v71 h_v72 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v73, s34, hinv34, h_v73⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 dropping h_v64 h_v71 h_v72 he_v73 e_v73 v64 v71 v72
    store_step with Store.apply_mk_rep s34 v63 v73 _ _ hinv34 h64 h_v63 h_v73 as ⟨v74, s35, hinv35, h_v74⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 dropping h_v63 h_v73 v63 v73
    store_step with Store.apply_mk_rep s35 v62 v74 _ _ hinv35 h64 h_v62 h_v74 as ⟨v75, s36, hinv36, h_v75⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping h_v62 h_v74 v62 v74
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s36 1#u32 (1) (by scalar_tac) hinv36 h64 as ⟨v76, s37, hinv37, h_v76⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 dropping
    have h_ite_v183 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v183 n ih s37 a0 v4 hinv37 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v183 as ⟨v183, s38, hinv38, h_v183⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_ite_v183
    have h_ite_v212 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v212 n ih s38 a0 v7 hinv38 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v212 as ⟨v212, s39, hinv39, h_v212⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_ite_v212
    store_step with ih.eo__24str_5foverlap_5frec s39 v183 v212 _ _ hinv39 h64 (hG.rem hrem) h_v183 h_v212 as ⟨v213, s40, hinv40, h_v213⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_v183 h_v212 v183 v212
    step as ⟨e_v214, he_v214⟩
    store_step with Store.builtin_spec_add s40 e_v214 (by rw [he_v214]; rfl) h_v76 h_v213 hinv40 h64 as ⟨v214, s41, hinv41, h_v214⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 dropping h_v213 h_v76 he_v214 e_v214 v213 v76
    store_step with Store.apply_mk_rep s41 v75 v214 _ _ hinv41 h64 h_v75 h_v214 as ⟨v215, s42, hinv42, h_v215⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping h_v214 h_v75 v214 v75
    store_step with Store.apply_mk_rep s42 v61 v215 _ _ hinv42 h64 h_v61 h_v215 as ⟨v216, s43, hinv43, h_v216⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v215 h_v61 v215 v61
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by scalar_tac) hinv43 h64 as ⟨v217, s44, hinv44, h_v217⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 dropping
    have h_ite_v324 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v324 n ih s44 a0 v4 hinv44 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v324 as ⟨v324, s45, hinv45, h_v324⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_ite_v324
    have h_ite_v353 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v353 n ih s45 a0 v7 hinv45 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v353 as ⟨v353, s46, hinv46, h_v353⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_ite_v353
    store_step with ih.eo__24str_5foverlap_5frec s46 v324 v353 _ _ hinv46 h64 (hG.rem hrem) h_v324 h_v353 as ⟨v354, s47, hinv47, h_v354⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_v324 h_v353 v324 v353
    step as ⟨e_v355, he_v355⟩
    store_step with Store.builtin_spec_add s47 e_v355 (by rw [he_v355]; rfl) h_v217 h_v354 hinv47 h64 as ⟨v355, s48, hinv48, h_v355⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 dropping h_v217 h_v354 he_v355 e_v355 v217 v354
    store_step with Store.apply_mk_rep s48 v216 v355 _ _ hinv48 h64 h_v216 h_v355 as ⟨v356, s49, hinv49, h_v356⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v216 h_v355 v216 v355
    store_step with Store.apply_mk_rep s49 v49 v356 _ _ hinv49 h64 h_v49 h_v356 as ⟨v357, s50, hinv50, h_v357⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 h_v48 dropping h_v356 h_v49 v356 v49
    store_step with Store.apply_mk_rep s50 v48 v357 _ _ hinv50 h64 h_v48 h_v357 as ⟨v358, s51, hinv51, h_v358⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 h_v44 dropping h_v357 h_v48 v357 v48
    store_step with Store.apply_mk_rep s51 v44 v358 _ _ hinv51 h64 h_v44 h_v358 as ⟨v359, s52, hinv52, h_v359⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 h_v40 dropping h_v358 h_v44 v358 v44
    store_step with Store.apply_mk_rep s52 v40 v359 _ _ hinv52 h64 h_v40 h_v359 as ⟨v360, s53, hinv53, h_v360⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 dropping h_v359 h_v40 v359 v40
    store_step with Store.apply_mk_rep s53 v39 v360 _ _ hinv53 h64 h_v39 h_v360 as ⟨v361, s54, hinv54, h_v361⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v360 h_v39 v360 v39
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s54 hinv54 h64 as ⟨v362, s55, hinv55, h_v362⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 dropping
    store_step with CtorSpec.eo_str_2esubstr.constant s55 hinv55 h64 as ⟨v363, s56, hinv56, h_v363⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v364, s57, hinv57, h_v364⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 dropping
    have h_ite_v371 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v371 n ih s57 a0 v4 hinv57 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v371 as ⟨v371, s58, hinv58, h_v371⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 dropping h_ite_v371
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by scalar_tac) hinv58 h64 as ⟨v372, s59, hinv59, h_v372⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 h_v364 h_v371 dropping
    step as ⟨e_v373, he_v373⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s59 e_v373 (by rw [he_v373]; rfl) h_v364 h_v371 h_v372 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v373, s60, hinv60, h_v373⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v363 dropping h_v364 h_v371 h_v372 he_v373 e_v373 v364 v371 v372
    store_step with Store.apply_mk_rep s60 v363 v373 _ _ hinv60 h64 h_v363 h_v373 as ⟨v374, s61, hinv61, h_v374⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping h_v363 h_v373 v363 v373
    store_step with CtorSpec.eo__2d.constant s61 hinv61 h64 as ⟨v375, s62, hinv62, h_v375⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 dropping
    store_step with CtorSpec.eo_str_2elen.constant s62 hinv62 h64 as ⟨v376, s63, hinv63, h_v376⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 dropping
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s63 hinv63 h64 as ⟨v377, s64, hinv64, h_v377⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 dropping
    have h_ite_v384 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v384 n ih s64 a0 v4 hinv64 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v384 as ⟨v384, s65, hinv65, h_v384⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_ite_v384
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by scalar_tac) hinv65 h64 as ⟨v385, s66, hinv66, h_v385⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v384 dropping
    step as ⟨e_v386, he_v386⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v386 (by rw [he_v386]; rfl) h_v377 h_v384 h_v385 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v386, s67, hinv67, h_v386⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 h_v376 dropping h_v377 h_v384 h_v385 he_v386 e_v386 v377 v384 v385
    store_step with Store.apply_mk_rep s67 v376 v386 _ _ hinv67 h64 h_v376 h_v386 as ⟨v387, s68, hinv68, h_v387⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v375 dropping h_v376 h_v386 v376 v386
    store_step with Store.apply_mk_rep s68 v375 v387 _ _ hinv68 h64 h_v375 h_v387 as ⟨v388, s69, hinv69, h_v388⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 dropping h_v375 h_v387 v375 v387
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s69 1#u32 (1) (by scalar_tac) hinv69 h64 as ⟨v389, s70, hinv70, h_v389⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 dropping
    have h_ite_v496 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v496 n ih s70 a0 v4 hinv70 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v496 as ⟨v496, s71, hinv71, h_v496⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_ite_v496
    have h_ite_v525 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v525 n ih s71 a0 v7 hinv71 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v525 as ⟨v525, s72, hinv72, h_v525⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_ite_v525
    store_step with ih.eo__24str_5foverlap_5frec s72 v496 v525 _ _ hinv72 h64 (hG.rem hrem) h_v496 h_v525 as ⟨v526, s73, hinv73, h_v526⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_v496 h_v525 v496 v525
    step as ⟨e_v527, he_v527⟩
    store_step with Store.builtin_spec_add s73 e_v527 (by rw [he_v527]; rfl) h_v389 h_v526 hinv73 h64 as ⟨v527, s74, hinv74, h_v527⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 h_v388 dropping h_v389 h_v526 he_v527 e_v527 v389 v526
    store_step with Store.apply_mk_rep s74 v388 v527 _ _ hinv74 h64 h_v388 h_v527 as ⟨v528, s75, hinv75, h_v528⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v374 dropping h_v388 h_v527 v388 v527
    store_step with Store.apply_mk_rep s75 v374 v528 _ _ hinv75 h64 h_v374 h_v528 as ⟨v529, s76, hinv76, h_v529⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping h_v374 h_v528 v374 v528
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s76 1#u32 (1) (by scalar_tac) hinv76 h64 as ⟨v530, s77, hinv77, h_v530⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 dropping
    have h_ite_v637 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v637 n ih s77 a0 v4 hinv77 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v637 as ⟨v637, s78, hinv78, h_v637⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 dropping h_ite_v637
    have h_ite_v666 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v666 n ih s78 a0 v7 hinv78 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v666 as ⟨v666, s79, hinv79, h_v666⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_ite_v666
    store_step with ih.eo__24str_5foverlap_5frec s79 v637 v666 _ _ hinv79 h64 (hG.rem hrem) h_v637 h_v666 as ⟨v667, s80, hinv80, h_v667⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 h_v530 dropping h_v637 h_v666 v637 v666
    step as ⟨e_v668, he_v668⟩
    store_step with Store.builtin_spec_add s80 e_v668 (by rw [he_v668]; rfl) h_v530 h_v667 hinv80 h64 as ⟨v668, s81, hinv81, h_v668⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 h_v529 dropping h_v530 h_v667 he_v668 e_v668 v530 v667
    store_step with Store.apply_mk_rep s81 v529 v668 _ _ hinv81 h64 h_v529 h_v668 as ⟨v669, s82, hinv82, h_v669⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v362 dropping h_v529 h_v668 v529 v668
    store_step with Store.apply_mk_rep s82 v362 v669 _ _ hinv82 h64 h_v362 h_v669 as ⟨v670, s83, hinv83, h_v670⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 dropping h_v362 h_v669 v362 v669
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s83 hinv83 h64 as ⟨v671, s84, hinv84, h_v671⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 dropping
    store_step with CtorSpec.eo__40purify.constant s84 hinv84 h64 as ⟨v672, s85, hinv85, h_v672⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 dropping
    store_step with CtorSpec.eo_str_2esubstr.constant s85 hinv85 h64 as ⟨v673, s86, hinv86, h_v673⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 dropping
    store_step with Store.apply_rep s86 v673 v24 _ _ hinv86 h64 h_v673 h_v24 (by ns_tac) (by ns_tac) as ⟨v674, s87, hinv87, h_v674⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 dropping h_v673 v673
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s87 0#u32 (0) (by scalar_tac) hinv87 h64 as ⟨v675, s88, hinv88, h_v675⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v674 dropping
    store_step with Store.apply_rep s88 v674 v675 _ _ hinv88 h64 h_v674 h_v675 (by ns_tac) (by ns_tac) as ⟨v676, s89, hinv89, h_v676⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 dropping h_v674 h_v675 v674 v675
    store_step with CtorSpec.eo__2d.constant s89 hinv89 h64 as ⟨v677, s90, hinv90, h_v677⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 dropping
    store_step with CtorSpec.eo_str_2elen.constant s90 hinv90 h64 as ⟨v678, s91, hinv91, h_v678⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v677 dropping
    store_step with Store.apply_rep s91 v678 v24 _ _ hinv91 h64 h_v678 h_v24 (by ns_tac) (by ns_tac) as ⟨v679, s92, hinv92, h_v679⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v677 dropping h_v678 v678
    store_step with Store.apply_rep s92 v677 v679 _ _ hinv92 h64 h_v677 h_v679 (by ns_tac) (by ns_tac) as ⟨v680, s93, hinv93, h_v680⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 dropping h_v677 h_v679 hinv92 s92 v677 v679
    store_step with CtorSpec.eo_str_2elen.constant s93 hinv93 h64 as ⟨v681, s94, hinv94, h_v681⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 dropping hinv93 s93
    store_step with CtorSpec.eo_str_2esubstr.constant s94 hinv94 h64 as ⟨v682, s95, hinv95, h_v682⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping hinv94 s94
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s95 hinv95 h64 as ⟨v683, s96, hinv96, h_v683⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 dropping hinv95 s95
    have h_ite_v690 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v690 n ih s96 a0 v4 hinv96 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v690 as ⟨v690, s97, hinv97, h_v690⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 dropping h_ite_v690 hinv96 s96
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s97 0#u32 (0) (by scalar_tac) hinv97 h64 as ⟨v691, s98, hinv98, h_v691⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 h_v690 dropping hinv97 s97
    step as ⟨e_v692, he_v692⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s98 e_v692 (by rw [he_v692]; rfl) h_v683 h_v690 h_v691 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v692, s99, hinv99, h_v692⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 dropping h_v683 h_v690 h_v691 he_v692 hinv98 e_v692 s98 v683 v690 v691
    store_step with Store.apply_mk_rep s99 v682 v692 _ _ hinv99 h64 h_v682 h_v692 as ⟨v693, s100, hinv100, h_v693⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping h_v682 h_v692 hinv99 s99 v682 v692
    store_step with CtorSpec.eo__2d.constant s100 hinv100 h64 as ⟨v694, s101, hinv101, h_v694⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 dropping hinv100 s100
    store_step with CtorSpec.eo_str_2elen.constant s101 hinv101 h64 as ⟨v695, s102, hinv102, h_v695⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 dropping hinv101 s101
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s102 hinv102 h64 as ⟨v696, s103, hinv103, h_v696⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 dropping hinv102 s102
    have h_ite_v703 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v703 n ih s103 a0 v4 hinv103 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v703 as ⟨v703, s104, hinv104, h_v703⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 dropping h_ite_v703 hinv103 s103
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s104 0#u32 (0) (by scalar_tac) hinv104 h64 as ⟨v704, s105, hinv105, h_v704⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 h_v703 dropping hinv104 s104
    step as ⟨e_v705, he_v705⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s105 e_v705 (by rw [he_v705]; rfl) h_v696 h_v703 h_v704 hinv105 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v705, s106, hinv106, h_v705⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 dropping h_v696 h_v703 h_v704 he_v705 hinv105 e_v705 s105 v696 v703 v704
    store_step with Store.apply_mk_rep s106 v695 v705 _ _ hinv106 h64 h_v695 h_v705 as ⟨v706, s107, hinv107, h_v706⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 dropping h_v695 h_v705 hinv106 s106 v695 v705
    store_step with Store.apply_mk_rep s107 v694 v706 _ _ hinv107 h64 h_v694 h_v706 as ⟨v707, s108, hinv108, h_v707⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 dropping h_v694 h_v706 hinv107 s107 v694 v706
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s108 1#u32 (1) (by scalar_tac) hinv108 h64 as ⟨v708, s109, hinv109, h_v708⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 dropping hinv108 s108
    have h_ite_v815 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v815 n ih s109 a0 v4 hinv109 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v815 as ⟨v815, s110, hinv110, h_v815⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_ite_v815 hinv109 s109
    have h_ite_v844 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v844 n ih s110 a0 v7 hinv110 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v844 as ⟨v844, s111, hinv111, h_v844⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping h_ite_v844 hinv110 s110
    store_step with ih.eo__24str_5foverlap_5frec s111 v815 v844 _ _ hinv111 h64 (hG.rem hrem) h_v815 h_v844 as ⟨v845, s112, hinv112, h_v845⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_v815 h_v844 hinv111 s111 v815 v844
    step as ⟨e_v846, he_v846⟩
    store_step with Store.builtin_spec_add s112 e_v846 (by rw [he_v846]; rfl) h_v708 h_v845 hinv112 h64 as ⟨v846, s113, hinv113, h_v846⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 dropping h_v708 h_v845 he_v846 hinv112 e_v846 s112 v708 v845
    store_step with Store.apply_mk_rep s113 v707 v846 _ _ hinv113 h64 h_v707 h_v846 as ⟨v847, s114, hinv114, h_v847⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 dropping h_v707 h_v846 hinv113 s113 v707 v846
    store_step with Store.apply_mk_rep s114 v693 v847 _ _ hinv114 h64 h_v693 h_v847 as ⟨v848, s115, hinv115, h_v848⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping h_v693 h_v847 hinv114 s114 v693 v847
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s115 1#u32 (1) (by scalar_tac) hinv115 h64 as ⟨v849, s116, hinv116, h_v849⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 dropping hinv115 s115
    have h_ite_v956 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v956 n ih s116 a0 v4 hinv116 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v956 as ⟨v956, s117, hinv117, h_v956⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_ite_v956 hinv116 s116
    have h_ite_v985 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v985 n ih s117 a0 v7 hinv117 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v985 as ⟨v985, s118, hinv118, h_v985⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping h_ite_v985 hinv117 s117
    store_step with ih.eo__24str_5foverlap_5frec s118 v956 v985 _ _ hinv118 h64 (hG.rem hrem) h_v956 h_v985 as ⟨v986, s119, hinv119, h_v986⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_v956 h_v985 hinv118 s118 v956 v985
    step as ⟨e_v987, he_v987⟩
    store_step with Store.builtin_spec_add s119 e_v987 (by rw [he_v987]; rfl) h_v849 h_v986 hinv119 h64 as ⟨v987, s120, hinv120, h_v987⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 dropping h_v849 h_v986 he_v987 hinv119 e_v987 s119 v849 v986
    store_step with Store.apply_mk_rep s120 v848 v987 _ _ hinv120 h64 h_v848 h_v987 as ⟨v988, s121, hinv121, h_v988⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping h_v848 h_v987 hinv120 s120 v848 v987
    store_step with Store.apply_mk_rep s121 v681 v988 _ _ hinv121 h64 h_v681 h_v988 as ⟨v989, s122, hinv122, h_v989⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 dropping h_v681 h_v988 hinv121 s121 v681 v988
    store_step with Store.apply_mk_rep s122 v680 v989 _ _ hinv122 h64 h_v680 h_v989 as ⟨v990, s123, hinv123, h_v990⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 h_v676 dropping h_v680 h_v989 hinv122 s122 v680 v989
    store_step with Store.apply_mk_rep s123 v676 v990 _ _ hinv123 h64 h_v676 h_v990 as ⟨v991, s124, hinv124, h_v991⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 h_v672 dropping h_v676 h_v990 hinv123 s123 v676 v990
    store_step with Store.apply_mk_rep s124 v672 v991 _ _ hinv124 h64 h_v672 h_v991 as ⟨v992, s125, hinv125, h_v992⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 dropping h_v672 h_v991 hinv124 s124 v672 v991
    store_step with ih.eo__24eo_5ftypeof s125 v992 _ hinv125 h64 (hG.rem hrem) h_v992 as ⟨v993, s126, hinv126, h_v993⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 h_v671 dropping h_v992 hinv125 s125 v992
    store_step with ih.eo__24eo_5fnil s126 v671 v993 _ _ hinv126 h64 (hG.rem hrem) h_v671 h_v993 as ⟨v994, s127, hinv127, h_v994⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 h_v670 dropping h_v671 h_v993 hinv126 s126 v671 v993
    store_step with Store.apply_mk_rep s127 v670 v994 _ _ hinv127 h64 h_v670 h_v994 as ⟨v995, s128, hinv128, h_v995⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v361 dropping h_v670 h_v994 hinv127 s127 v670 v994
    store_step with Store.apply_mk_rep s128 v361 v995 _ _ hinv128 h64 h_v361 h_v995 as ⟨v996, s129, hinv129, h_v996⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v361 h_v995 hinv128 s128 v361 v995
    ite_done hinv129 hG with (eo_ite_true_rep _ hx_39 h_v996)
  · ite_branch hbv_39
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v997, s12, hinv12, h_v997⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping
    store_step with CtorSpec.eo_str_2esubstr.constant s12 hinv12 h64 as ⟨v998, s13, hinv13, h_v998⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 dropping hinv12 s12
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v999, s14, hinv14, h_v999⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v998 dropping hinv13 s13
    have h_ite_v1006 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1006 n ih s14 a0 v4 hinv14 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1006 as ⟨v1006, s15, hinv15, h_v1006⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v998 h_v999 dropping h_ite_v1006 hinv14 s14
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v1007, s16, hinv16, h_v1007⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v998 h_v999 h_v1006 dropping hinv15 s15
    step as ⟨e_v1008, he_v1008⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s16 e_v1008 (by rw [he_v1008]; rfl) h_v999 h_v1006 h_v1007 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1008, s17, hinv17, h_v1008⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v998 dropping h_v1006 h_v1007 h_v999 he_v1008 hinv16 e_v1008 s16 v1006 v1007 v999
    store_step with Store.apply_mk_rep s17 v998 v1008 _ _ hinv17 h64 h_v998 h_v1008 as ⟨v1009, s18, hinv18, h_v1009⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 dropping h_v1008 h_v998 hinv17 s17 v1008 v998
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by scalar_tac) hinv18 h64 as ⟨v1010, s19, hinv19, h_v1010⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v1009 dropping hinv18 s18
    store_step with Store.apply_mk_rep s19 v1009 v1010 _ _ hinv19 h64 h_v1009 h_v1010 as ⟨v1011, s20, hinv20, h_v1011⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 dropping h_v1009 h_v1010 hinv19 s19 v1009 v1010
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s20 1#u32 (1) (by scalar_tac) hinv20 h64 as ⟨v1012, s21, hinv21, h_v1012⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v1011 dropping hinv20 s20
    have h_ite_v1119 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1119 n ih s21 a0 v4 hinv21 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1119 as ⟨v1119, s22, hinv22, h_v1119⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v1011 h_v1012 dropping h_ite_v1119 hinv21 s21
    have h_ite_v1148 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1148 n ih s22 a0 v7 hinv22 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v1148 as ⟨v1148, s23, hinv23, h_v1148⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v1011 h_v1012 h_v1119 dropping h_ite_v1148 hinv22 s22
    store_step with ih.eo__24str_5foverlap_5frec s23 v1119 v1148 _ _ hinv23 h64 (hG.rem hrem) h_v1119 h_v1148 as ⟨v1149, s24, hinv24, h_v1149⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v1011 h_v1012 dropping h_v1119 h_v1148 hinv23 s23 v1119 v1148
    step as ⟨e_v1150, he_v1150⟩
    store_step with Store.builtin_spec_add s24 e_v1150 (by rw [he_v1150]; rfl) h_v1012 h_v1149 hinv24 h64 as ⟨v1150, s25, hinv25, h_v1150⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 h_v1011 dropping h_v1012 h_v1149 he_v1150 hinv24 e_v1150 s24 v1012 v1149
    store_step with Store.apply_mk_rep s25 v1011 v1150 _ _ hinv25 h64 h_v1011 h_v1150 as ⟨v1151, s26, hinv26, h_v1151⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v997 dropping h_v1011 h_v1150 hinv25 s25 v1011 v1150
    store_step with Store.apply_mk_rep s26 v997 v1151 _ _ hinv26 h64 h_v997 h_v1151 as ⟨v1152, s27, hinv27, h_v1152⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v1151 h_v997 hinv26 s26 v1151 v997
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s27 hinv27 h64 as ⟨v1153, s28, hinv28, h_v1153⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 dropping hinv27 s27
    store_step with CtorSpec.eo__40purify.constant s28 hinv28 h64 as ⟨v1154, s29, hinv29, h_v1154⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 dropping hinv28 s28
    store_step with CtorSpec.eo_str_2esubstr.constant s29 hinv29 h64 as ⟨v1155, s30, hinv30, h_v1155⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 dropping hinv29 s29
    store_step with Store.apply_rep s30 v1155 v24 _ _ hinv30 h64 h_v1155 h_v24 (by ns_tac) (by ns_tac) as ⟨v1156, s31, hinv31, h_v1156⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 dropping h_v1155 hinv30 s30 v1155
    store_step with CtorSpec.eo_str_2elen.constant s31 hinv31 h64 as ⟨v1157, s32, hinv32, h_v1157⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 dropping hinv31 s31
    store_step with CtorSpec.eo_str_2esubstr.constant s32 hinv32 h64 as ⟨v1158, s33, hinv33, h_v1158⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping hinv32 s32
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s33 hinv33 h64 as ⟨v1159, s34, hinv34, h_v1159⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 dropping hinv33 s33
    have h_ite_v1166 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1166 n ih s34 a0 v4 hinv34 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1166 as ⟨v1166, s35, hinv35, h_v1166⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_ite_v1166 hinv34 s34
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s35 0#u32 (0) (by scalar_tac) hinv35 h64 as ⟨v1167, s36, hinv36, h_v1167⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1166 dropping hinv35 s35
    step as ⟨e_v1168, he_v1168⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s36 e_v1168 (by rw [he_v1168]; rfl) h_v1159 h_v1166 h_v1167 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1168, s37, hinv37, h_v1168⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 dropping h_v1159 h_v1166 h_v1167 he_v1168 hinv36 e_v1168 s36 v1159 v1166 v1167
    store_step with Store.apply_mk_rep s37 v1158 v1168 _ _ hinv37 h64 h_v1158 h_v1168 as ⟨v1169, s38, hinv38, h_v1169⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1158 h_v1168 hinv37 s37 v1158 v1168
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by scalar_tac) hinv38 h64 as ⟨v1170, s39, hinv39, h_v1170⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1169 dropping hinv38 s38
    store_step with Store.apply_mk_rep s39 v1169 v1170 _ _ hinv39 h64 h_v1169 h_v1170 as ⟨v1171, s40, hinv40, h_v1171⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1169 h_v1170 hinv39 s39 v1169 v1170
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s40 1#u32 (1) (by scalar_tac) hinv40 h64 as ⟨v1172, s41, hinv41, h_v1172⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 dropping hinv40 s40
    have h_ite_v1279 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1279 n ih s41 a0 v4 hinv41 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1279 as ⟨v1279, s42, hinv42, h_v1279⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_ite_v1279 hinv41 s41
    have h_ite_v1308 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1308 n ih s42 a0 v7 hinv42 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v1308 as ⟨v1308, s43, hinv43, h_v1308⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_ite_v1308 hinv42 s42
    store_step with ih.eo__24str_5foverlap_5frec s43 v1279 v1308 _ _ hinv43 h64 (hG.rem hrem) h_v1279 h_v1308 as ⟨v1309, s44, hinv44, h_v1309⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1279 h_v1308 hinv43 s43 v1279 v1308
    step as ⟨e_v1310, he_v1310⟩
    store_step with Store.builtin_spec_add s44 e_v1310 (by rw [he_v1310]; rfl) h_v1172 h_v1309 hinv44 h64 as ⟨v1310, s45, hinv45, h_v1310⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 dropping h_v1172 h_v1309 he_v1310 hinv44 e_v1310 s44 v1172 v1309
    store_step with Store.apply_mk_rep s45 v1171 v1310 _ _ hinv45 h64 h_v1171 h_v1310 as ⟨v1311, s46, hinv46, h_v1311⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1171 h_v1310 hinv45 s45 v1171 v1310
    store_step with Store.apply_mk_rep s46 v1157 v1311 _ _ hinv46 h64 h_v1157 h_v1311 as ⟨v1312, s47, hinv47, h_v1312⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1156 dropping h_v1157 h_v1311 hinv46 s46 v1157 v1311
    store_step with Store.apply_mk_rep s47 v1156 v1312 _ _ hinv47 h64 h_v1156 h_v1312 as ⟨v1313, s48, hinv48, h_v1313⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 dropping h_v1156 h_v1312 hinv47 s47 v1156 v1312
    store_step with CtorSpec.eo__2d.constant s48 hinv48 h64 as ⟨v1314, s49, hinv49, h_v1314⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1313 dropping hinv48 s48
    store_step with CtorSpec.eo_str_2elen.constant s49 hinv49 h64 as ⟨v1315, s50, hinv50, h_v1315⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v1152 h_v1153 h_v1154 h_v1313 h_v1314 dropping hinv49 s49
    store_step with Store.apply_rep s50 v1315 v24 _ _ hinv50 h64 h_v1315 h_v24 (by ns_tac) (by ns_tac) as ⟨v1316, s51, hinv51, h_v1316⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1314 dropping h_v1315 h_v24 hinv50 s50 v1315 v24
    store_step with Store.apply_rep s51 v1314 v1316 _ _ hinv51 h64 h_v1314 h_v1316 (by ns_tac) (by ns_tac) as ⟨v1317, s52, hinv52, h_v1317⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 dropping h_v1314 h_v1316 hinv51 s51 v1314 v1316
    store_step with CtorSpec.eo_str_2elen.constant s52 hinv52 h64 as ⟨v1318, s53, hinv53, h_v1318⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 dropping hinv52 s52
    store_step with CtorSpec.eo_str_2esubstr.constant s53 hinv53 h64 as ⟨v1319, s54, hinv54, h_v1319⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping hinv53 s53
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s54 hinv54 h64 as ⟨v1320, s55, hinv55, h_v1320⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 dropping hinv54 s54
    have h_ite_v1327 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1327 n ih s55 a0 v4 hinv55 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1327 as ⟨v1327, s56, hinv56, h_v1327⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_ite_v1327 hinv55 s55
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s56 0#u32 (0) (by scalar_tac) hinv56 h64 as ⟨v1328, s57, hinv57, h_v1328⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1327 dropping hinv56 s56
    step as ⟨e_v1329, he_v1329⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s57 e_v1329 (by rw [he_v1329]; rfl) h_v1320 h_v1327 h_v1328 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1329, s58, hinv58, h_v1329⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 dropping h_v1320 h_v1327 h_v1328 he_v1329 hinv57 e_v1329 s57 v1320 v1327 v1328
    store_step with Store.apply_mk_rep s58 v1319 v1329 _ _ hinv58 h64 h_v1319 h_v1329 as ⟨v1330, s59, hinv59, h_v1330⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1319 h_v1329 hinv58 s58 v1319 v1329
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s59 0#u32 (0) (by scalar_tac) hinv59 h64 as ⟨v1331, s60, hinv60, h_v1331⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1330 dropping hinv59 s59
    store_step with Store.apply_mk_rep s60 v1330 v1331 _ _ hinv60 h64 h_v1330 h_v1331 as ⟨v1332, s61, hinv61, h_v1332⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1330 h_v1331 hinv60 s60 v1330 v1331
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s61 1#u32 (1) (by scalar_tac) hinv61 h64 as ⟨v1333, s62, hinv62, h_v1333⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 dropping hinv61 s61
    have h_ite_v1440 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1440 n ih s62 a0 v4 hinv62 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1440 as ⟨v1440, s63, hinv63, h_v1440⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_ite_v1440 hinv62 s62
    have h_ite_v1469 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1469 n ih s63 a0 v7 hinv63 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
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
    have h_ite_v1487 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1487 n ih s75 a0 v4 hinv75 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1487 as ⟨v1487, s76, hinv76, h_v1487⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_ite_v1487 hinv75 s75
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s76 0#u32 (0) (by scalar_tac) hinv76 h64 as ⟨v1488, s77, hinv77, h_v1488⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1487 dropping hinv76 s76
    step as ⟨e_v1489, he_v1489⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s77 e_v1489 (by rw [he_v1489]; rfl) h_v1480 h_v1487 h_v1488 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1489, s78, hinv78, h_v1489⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1479 dropping h_v1480 h_v1487 h_v1488 he_v1489 hinv77 e_v1489 s77 v1480 v1487 v1488
    store_step with Store.apply_mk_rep s78 v1479 v1489 _ _ hinv78 h64 h_v1479 h_v1489 as ⟨v1490, s79, hinv79, h_v1490⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 dropping h_v1479 h_v1489 hinv78 s78 v1479 v1489
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by scalar_tac) hinv79 h64 as ⟨v1491, s80, hinv80, h_v1491⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1490 dropping hinv79 s79
    store_step with Store.apply_mk_rep s80 v1490 v1491 _ _ hinv80 h64 h_v1490 h_v1491 as ⟨v1492, s81, hinv81, h_v1492⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 dropping h_v1490 h_v1491 hinv80 s80 v1490 v1491
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s81 1#u32 (1) (by scalar_tac) hinv81 h64 as ⟨v1493, s82, hinv82, h_v1493⟩ growing hG carrying h_a0 h_v4 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 dropping hinv81 s81
    have h_ite_v1600 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1600 n ih s82 a0 v4 hinv82 h64 (hG.rem hrem) h_a0 h_v4 hn_a0 hn_v4
    store_step with h_ite_v1600 as ⟨v1600, s83, hinv83, h_v1600⟩ growing hG carrying h_a0 h_v7 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_ite_v1600 h_v4 hinv82 s82 v4
    have h_ite_v1629 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1629 n ih s83 a0 v7 hinv83 h64 (hG.rem hrem) h_a0 h_v7 hn_a0 hn_v7
    store_step with h_ite_v1629 as ⟨v1629, s84, hinv84, h_v1629⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_a0 h_ite_v1629 h_v7 hinv83 s83 v7
    store_step with ih.eo__24str_5foverlap_5frec s84 v1600 v1629 _ _ hinv84 h64 (hG.rem hrem) h_v1600 h_v1629 as ⟨v1630, s85, hinv85, h_v1630⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_v1600 h_v1629 hinv84 s84 v1600 v1629
    step as ⟨e_v1631, he_v1631⟩
    store_step with Store.builtin_spec_add s85 e_v1631 (by rw [he_v1631]; rfl) h_v1493 h_v1630 hinv85 h64 as ⟨v1631, s86, hinv86, h_v1631⟩ growing hG carrying h_v1152 h_v1477 h_v1478 h_v1492 dropping h_v1493 h_v1630 he_v1631 hinv85 e_v1631 s85 v1493 v1630
    store_step with Store.apply_mk_rep s86 v1492 v1631 _ _ hinv86 h64 h_v1492 h_v1631 as ⟨v1632, s87, hinv87, h_v1632⟩ growing hG carrying h_v1152 h_v1477 h_v1478 dropping h_v1492 h_v1631 hinv86 s86 v1492 v1631
    store_step with ih.eo__24eo_5ftypeof s87 v1632 _ hinv87 h64 (hG.rem hrem) h_v1632 as ⟨v1633, s88, hinv88, h_v1633⟩ growing hG carrying h_v1152 h_v1477 h_v1478 dropping h_v1632 hinv87 s87 v1632
    store_step with ih.eo__24eo_5fnil s88 v1478 v1633 _ _ hinv88 h64 (hG.rem hrem) h_v1478 h_v1633 as ⟨v1634, s89, hinv89, h_v1634⟩ growing hG carrying h_v1152 h_v1477 dropping h_v1478 h_v1633 hinv88 s88 v1478 v1633
    store_step with Store.apply_mk_rep s89 v1477 v1634 _ _ hinv89 h64 h_v1477 h_v1634 as ⟨v1635, s90, hinv90, h_v1635⟩ growing hG carrying h_v1152 dropping h_v1477 h_v1634 hinv89 s89 v1477 v1634
    store_step with Store.apply_mk_rep s90 v1152 v1635 _ _ hinv90 h64 h_v1152 h_v1635 as ⟨v1636, s91, hinv91, h_v1636⟩ growing hG carrying dropping h_v1152 h_v1635 hinv90 s90 v1152 v1635
    ite_done hinv91 hG with (eo_ite_false_rep _ hx_39 h_v1636)
  · ite_branch hbv_39
    ite_stuck hinv11 hG with hx_39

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
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v24 dropping h_v23 h_v25 hinv4 s4 v23 v25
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
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v34 dropping hinv7 s7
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
    have h_ite_v1637 := case_0_eo__24eo_5fprog_5fconcat_5fcprop_ite_v1637 n ih s11 a0 v24 v4 v7 hinv11 h64 (hG.rem hrem) h_a0 h_v24 h_v4 h_v7 hn_a0 hn_v24 hn_v4 hn_v7
    store_step with h_ite_v1637 as ⟨v1637, s12, hinv12, h_v1637⟩ growing hG carrying h_v38 dropping h_a0 h_ite_v1637 h_v24 h_v4 h_v7 hinv11 s11 v24 v4 v7
    store_step with Store.apply_mk_rep s12 v38 v1637 _ _ hinv12 h64 h_v38 h_v1637 as ⟨v1638, s13, hinv13, h_v1638⟩ growing hG carrying dropping h_v1637 h_v38 hinv12 s12 v1637 v38
    req_done hinv13 hG with h_v1638 using hq_v36)
  store_step with h_req_v1639 as ⟨v1639, s14, hinv14, h_v1639⟩ growing hG carrying dropping h_req_v1639 h_v24 h_v36 h_v4 h_v7 hinv9 s9 v24 v36 v4 v7
  case_done hinv14 hG with h_v1639 in EoCases.__eo_prog_concat_cprop.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7 hn_v12 hn_v13 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24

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
  case_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0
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
