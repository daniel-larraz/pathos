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

theorem case_0_eo__24str_5fre_5fconsume_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fconsume_5finter s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_inter.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_inter.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fconsume_5finter
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_inter.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_inter.case_0
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_inter.case_0
  store_step with CtorSpec.eo_re_2eall.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v2 v7 with h_v2 h_v7 using hinv2 else hinv2 hG in EoCases.__str_re_consume_inter.case_0
  store_step with ih.eo__24str_5fre_5fconsume_5frec s2 a0 v5 a2 _ _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_a0 h_a2 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__str_re_consume_inter.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_re_consume_inter`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fconsume_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fconsume_5finter s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_inter.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_inter.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fconsume_5finter
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_inter.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fconsume_5finter_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5fre_5fconsume_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fconsume_5finter s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_inter.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_inter.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fconsume_5finter
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_inter.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_inter.case_1
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_inter.case_1
  store_step with ih.eo__24str_5fre_5fconsume_5frec s1 a0 v5 a2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_is_eq s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  have h_ite_v45 := (show if_4_eo__24str_5fre_5fconsume_5finter s4 v9 a0 v5 a2 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24str_5fre_5fconsume_5finter
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v9 v9
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_10 h_v10)
    · ite_branch hbv_10
      store_step with ih.eo__24str_5fre_5fconsume_5frec s4 a0 v5 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v9 v9
      store_step with ih.eo__24str_5fmembership_5fre s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v11 v11
      store_step with CtorSpec.eo_str_2eto_5fre.constant s6 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v12 dropping hinv6 s6
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s7 _ _ rfl hinv7 h64 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v12 h_v13 dropping hinv7 s7
      store_step with Store.apply_rep s8 v13 v14 _ _ hinv8 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s9, hinv9, h_v15⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v12 dropping h_v13 h_v14 hinv8 s8 v13 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_eq s9 e_v16 (by rw [he_v16]; rfl) h_v12 h_v15 hinv9 h64 as ⟨v16, s10, hinv10, h_v16⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v12 h_v15 he_v16 hinv9 e_v16 s9 v12 v15
      have h_ite_v44 := (show if_3_eo__24str_5fre_5fconsume_5finter s10 v16 a0 v2 a2 v5 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_3_eo__24str_5fre_5fconsume_5finter
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s10
        rcases Store.boolean_value_term h_v16 with ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩
        · ite_branch hbv_17
          store_step with ih.eo__24str_5fre_5fconsume_5finter s10 a0 v2 a2 _ _ _ hinv10 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v16 v16
          store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v17 dropping
          step as ⟨e_v19, he_v19⟩
          store_step with Store.builtin_spec_is_eq s12 e_v19 (by rw [he_v19]; rfl) h_v17 h_v18 hinv12 h64 as ⟨v19, s13, hinv13, h_v19⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v17 h_v18 he_v19 e_v19 v17 v18
          have h_ite_v32 := (show if_1_eo__24str_5fre_5fconsume_5finter s13 v19 a0 v5 a2 v2 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_1_eo__24str_5fre_5fconsume_5finter
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s13
            rcases Store.boolean_value_term h_v19 with ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩
            · ite_branch hbv_20
              store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v20, s14, hinv14, h_v20⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v19 v19
              ite_done hinv14 hG with (eo_ite_true_rep _ hx_20 h_v20)
            · ite_branch hbv_20
              store_step with ih.eo__24str_5fre_5fconsume_5frec s13 a0 v5 a2 _ _ _ hinv13 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v21, s14, hinv14, h_v21⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v19 v19
              store_step with ih.eo__24str_5fre_5fconsume_5finter s14 a0 v2 a2 _ _ _ hinv14 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v22, s15, hinv15, h_v22⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v21 dropping
              step as ⟨e_v23, he_v23⟩
              store_step with Store.builtin_spec_eq s15 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv15 h64 as ⟨v23, s16, hinv16, h_v23⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v21 h_v22 he_v23 e_v23 v21 v22
              have h_ite_v31 := (show if_0_eo__24str_5fre_5fconsume_5finter s16 v23 a0 v5 a2 v2 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_0_eo__24str_5fre_5fconsume_5finter
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s16
                rcases Store.boolean_value_term h_v23 with ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩
                · ite_branch hbv_24
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s16 a0 v5 a2 _ _ _ hinv16 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v24, s17, hinv17, h_v24⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v23 v23
                  ite_done hinv17 hG with (eo_ite_true_rep _ hx_24 h_v24)
                · ite_branch hbv_24
                  store_step with CtorSpec.eo_str_2ein_5fre.constant s16 hinv16 h64 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v23 v23
                  store_step with Store.apply_rep s17 v25 a0 _ _ hinv17 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v25 v25
                  store_step with CtorSpec.eo_re_2einter.constant s18 hinv18 h64 as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v26 dropping
                  store_step with Store.apply_rep s19 v27 v5 _ _ hinv19 h64 h_v27 h_v5 (by ns_tac) (by ns_tac) as ⟨v28, s20, hinv20, h_v28⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v26 dropping h_v27 v27
                  store_step with Store.apply_rep s20 v28 v2 _ _ hinv20 h64 h_v28 h_v2 (by ns_tac) (by ns_tac) as ⟨v29, s21, hinv21, h_v29⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v26 dropping h_v28 hinv20 s20 v28
                  store_step with Store.apply_rep s21 v26 v29 _ _ hinv21 h64 h_v26 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s22, hinv22, h_v30⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v26 h_v29 hinv21 s21 v26 v29
                  ite_done hinv22 hG with (eo_ite_false_rep _ hx_24 h_v30)
                · ite_branch hbv_24
                  ite_stuck hinv16 hG with hx_24)
              store_step with h_ite_v31 as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_ite_v31 h_v23 v23
              ite_done hinv17 hG with (eo_ite_false_rep _ hx_20 h_v31)
            · ite_branch hbv_20
              ite_stuck hinv13 hG with hx_20)
          store_step with h_ite_v32 as ⟨v32, s14, hinv14, h_v32⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_ite_v32 h_v19 v19
          ite_done hinv14 hG with (eo_ite_true_rep _ hx_17 h_v32)
        · ite_branch hbv_17
          store_step with ih.eo__24str_5fre_5fconsume_5finter s10 a0 v2 a2 _ _ _ hinv10 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v33, s11, hinv11, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_v16 v16
          store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v34, s12, hinv12, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v33 dropping
          step as ⟨e_v35, he_v35⟩
          store_step with Store.builtin_spec_is_eq s12 e_v35 (by rw [he_v35]; rfl) h_v33 h_v34 hinv12 h64 as ⟨v35, s13, hinv13, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v33 h_v34 he_v35 hinv12 e_v35 s12 v33 v34
          have h_ite_v43 := (show if_2_eo__24str_5fre_5fconsume_5finter s13 v35 a0 v5 v2 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_2_eo__24str_5fre_5fconsume_5finter
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s13
            rcases Store.boolean_value_term h_v35 with ⟨hx_36, hbv_36⟩ | ⟨hx_36, hbv_36⟩ | ⟨hx_36, hbv_36⟩
            · ite_branch hbv_36
              store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v36, s14, hinv14, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v35 v35
              ite_done hinv14 hG with (eo_ite_true_rep _ hx_36 h_v36)
            · ite_branch hbv_36
              store_step with CtorSpec.eo_str_2ein_5fre.constant s13 hinv13 h64 as ⟨v37, s14, hinv14, h_v37⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v35 v35
              store_step with Store.apply_rep s14 v37 a0 _ _ hinv14 h64 h_v37 h_a0 (by ns_tac) (by ns_tac) as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v37 v37
              store_step with CtorSpec.eo_re_2einter.constant s15 hinv15 h64 as ⟨v39, s16, hinv16, h_v39⟩ growing hG carrying h_v2 h_v5 h_v38 dropping hinv15 s15
              store_step with Store.apply_rep s16 v39 v5 _ _ hinv16 h64 h_v39 h_v5 (by ns_tac) (by ns_tac) as ⟨v40, s17, hinv17, h_v40⟩ growing hG carrying h_v2 h_v38 dropping h_v39 h_v5 hinv16 s16 v39 v5
              store_step with Store.apply_rep s17 v40 v2 _ _ hinv17 h64 h_v40 h_v2 (by ns_tac) (by ns_tac) as ⟨v41, s18, hinv18, h_v41⟩ growing hG carrying h_v38 dropping h_v2 h_v40 hinv17 s17 v2 v40
              store_step with Store.apply_rep s18 v38 v41 _ _ hinv18 h64 h_v38 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s19, hinv19, h_v42⟩ growing hG carrying dropping h_v38 h_v41 hinv18 s18 v38 v41
              ite_done hinv19 hG with (eo_ite_false_rep _ hx_36 h_v42)
            · ite_branch hbv_36
              ite_stuck hinv13 hG with hx_36)
          store_step with h_ite_v43 as ⟨v43, s14, hinv14, h_v43⟩ growing hG carrying dropping h_a0 h_ite_v43 h_v2 h_v35 h_v5 hinv13 s13 v2 v35 v5
          ite_done hinv14 hG with (eo_ite_false_rep _ hx_17 h_v43)
        · ite_branch hbv_17
          ite_stuck hinv10 hG with hx_17)
      store_step with h_ite_v44 as ⟨v44, s11, hinv11, h_v44⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v44 h_v16 h_v2 h_v5 hinv10 s10 v16 v2 v5
      ite_done hinv11 hG with (eo_ite_false_rep _ hx_10 h_v44)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v45 as ⟨v45, s5, hinv5, h_v45⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v45 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v45 in EoCases.__str_re_consume_inter.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$str_re_consume_inter`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fre_5fconsume_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fre_5fconsume_5finter s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_inter.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_inter.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fre_5fconsume_5finter
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_inter.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fre_5fconsume_5finter_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

/-- logos's `__str_re_consume_inter` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fconsume_5finter.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_re_consume_inter x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_consume_inter.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_inter.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_consume_inter
  unfold EoCases.__str_re_consume_inter.case_0 EoCases.__str_re_consume_inter.case_1
  logos_eq

theorem body_eo__24str_5fre_5fconsume_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5fre_5fconsume_5finter s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume_inter x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fconsume_5finter.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24str_5fre_5fconsume_5finter
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24str_5fre_5fconsume_5finter_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with try_1_eo__24str_5fre_5fconsume_5finter_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_re_consume_inter.case_0 EoCases.__str_re_consume_inter.case_1

theorem eo__24str_5fre_5fconsume_5finter_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fconsume_5finter.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5fre_5fconsume_5finter
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1111#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5fre_5fconsume_5finter s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_re_consume_inter x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1111 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1111 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fconsume_5finter_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v15 h_v16 dropping h_v11 h_v12 h_v13 hinv2 s2 v11 v12 v13
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 dropping h_v15 h_v17 hinv3 s3 v15 v17
  pat_same v16 v18 with h_v16 h_v18 using hinv4 else hinv4 hG in EoCases.__str_re_consume_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 dropping h_v16 h_v18 hinv4 s4 v16 v18
  store_step with Store.apply_rep s5 v19 v5 _ _ hinv5 h64 h_v19 h_v5 (by ns_tac) (by ns_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_a2 h_v2 h_v9 dropping h_v19 h_v5 hinv5 s5 v19 v5
  store_step with Store.apply_rep s6 v20 v2 _ _ hinv6 h64 h_v20 h_v2 (by ns_tac) (by ns_tac) as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_a2 h_v9 dropping h_v2 h_v20 hinv6 s6 v2 v20
  case_again hinv7 hG with h_v21 h_v9 h_a2 in EoCases.__str_re_consume_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16

/-- Case 0 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_1
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_1
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_1
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v15 h_v16 dropping h_v11 h_v12 h_v13 hinv2 s2 v11 v12 v13
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_1
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_eq s3 e_v18 (by rw [he_v18]; rfl) h_v5 h_v16 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 dropping h_v15 h_v17 he_v18 hinv3 e_v18 s3 v15 v17
  have h_ite_v40 := (show if_2_eo__24str_5fre_5fconsume_5frec s4 v18 v2 v9 a2 v5 v16 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fre_5fconsume_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
    · ite_branch hbv_19
      store_step with ih.eo__24str_5fre_5fconsume_5frec s4 v2 v9 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_v2 h_v9 h_a2 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_a2 h_v18 v18
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_19 h_v19)
    · ite_branch hbv_19
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_len s4 e_v20 (by rw [he_v20]; rfl) h_v5 hinv4 h64 as ⟨v20, s5, hinv5, h_v20⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v18 he_v20 e_v20 v18
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v21, s6, hinv6, h_v21⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 dropping
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_is_eq s6 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv6 h64 as ⟨v22, s7, hinv7, h_v22⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v20 h_v21 he_v22 hinv6 e_v22 s6 v20 v21
      step as ⟨e_v23, he_v23⟩
      store_step with Store.builtin_spec_len s7 e_v23 (by rw [he_v23]; rfl) h_v16 hinv7 h64 as ⟨v23, s8, hinv8, h_v23⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v22 dropping he_v23 hinv7 e_v23 s7
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s8 1#u32 (1) (by rfl) hinv8 h64 as ⟨v24, s9, hinv9, h_v24⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v22 h_v23 dropping hinv8 s8
      step as ⟨e_v25, he_v25⟩
      store_step with Store.builtin_spec_is_eq s9 e_v25 (by rw [he_v25]; rfl) h_v23 h_v24 hinv9 h64 as ⟨v25, s10, hinv10, h_v25⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v22 dropping h_v23 h_v24 he_v25 hinv9 e_v25 s9 v23 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_and s10 e_v26 (by rw [he_v26]; rfl) h_v22 h_v25 hinv10 h64 as ⟨v26, s11, hinv11, h_v26⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v22 h_v25 he_v26 hinv10 e_v26 s10 v22 v25
      have h_ite_v39 := (show if_1_eo__24str_5fre_5fconsume_5frec s11 v26 v5 v2 v16 v9 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24str_5fre_5fconsume_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s11
        rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
        · ite_branch hbv_27
          store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v27, s12, hinv12, h_v27⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v26 v26
          ite_done hinv12 hG with (eo_ite_true_rep _ hx_27 h_v27)
        · ite_branch hbv_27
          store_step with CtorSpec.eo_str_2ein_5fre.constant s11 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v26 v26
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v28 dropping
          store_step with Store.apply_rep s13 v29 v5 _ _ hinv13 h64 h_v29 h_v5 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_v2 h_v9 h_v16 h_v28 dropping h_v29 h_v5 hinv13 s13 v29 v5
          store_step with Store.apply_rep s14 v30 v2 _ _ hinv14 h64 h_v30 h_v2 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_v9 h_v16 h_v28 dropping h_v2 h_v30 hinv14 s14 v2 v30
          store_step with Store.apply_rep s15 v28 v31 _ _ hinv15 h64 h_v28 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_v9 h_v16 dropping h_v28 h_v31 hinv15 s15 v28 v31
          store_step with CtorSpec.eo_re_2e_2b_2b.constant s16 hinv16 h64 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_v9 h_v16 h_v32 dropping hinv16 s16
          store_step with CtorSpec.eo_str_2eto_5fre.constant s17 hinv17 h64 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_v9 h_v16 h_v32 h_v33 dropping hinv17 s17
          store_step with Store.apply_rep s18 v34 v16 _ _ hinv18 h64 h_v34 h_v16 (by ns_tac) (by ns_tac) as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_v9 h_v32 h_v33 dropping h_v16 h_v34 hinv18 s18 v16 v34
          store_step with Store.apply_rep s19 v33 v35 _ _ hinv19 h64 h_v33 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_v9 h_v32 dropping h_v33 h_v35 hinv19 s19 v33 v35
          store_step with Store.apply_rep s20 v36 v9 _ _ hinv20 h64 h_v36 h_v9 (by ns_tac) (by ns_tac) as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_v32 dropping h_v36 h_v9 hinv20 s20 v36 v9
          store_step with Store.apply_rep s21 v32 v37 _ _ hinv21 h64 h_v32 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying dropping h_v32 h_v37 hinv21 s21 v32 v37
          ite_done hinv22 hG with (eo_ite_false_rep _ hx_27 h_v38)
        · ite_branch hbv_27
          ite_stuck hinv11 hG with hx_27)
      store_step with h_ite_v39 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying dropping h_ite_v39 h_v16 h_v2 h_v26 h_v5 h_v9 hinv11 s11 v16 v2 v26 v5 v9
      ite_done hinv12 hG with (eo_ite_false_rep _ hx_19 h_v39)
    · ite_branch hbv_19
      ite_stuck hinv4 hG with hx_19)
  store_step with h_ite_v40 as ⟨v40, s5, hinv5, h_v40⟩ growing hG carrying dropping h_ite_v40 h_v16 h_v18 h_v2 h_v5 h_v9 hinv4 s4 v16 v18 v2 v5 v9
  case_done hinv5 hG with h_v40 in EoCases.__str_re_consume_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16

/-- Case 1 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_2_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_2
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_2
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_2
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_2
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_2
  store_step with CtorSpec.eo_re_2erange.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_2
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_len s3 e_v21 (by rw [he_v21]; rfl) h_v5 hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v18 h_v20 he_v21 hinv3 e_v21 s3 v18 v20
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v21 dropping hinv4 s4
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_is_eq s5 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v21 h_v22 he_v23 hinv5 e_v23 s5 v21 v22
  step as ⟨e_v24, he_v24⟩
  store_step with Store.builtin_spec_len s6 e_v24 (by rw [he_v24]; rfl) h_v19 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 dropping he_v24 hinv6 e_v24 s6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by rfl) hinv7 h64 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 h_v24 dropping hinv7 s7
  step as ⟨e_v26, he_v26⟩
  store_step with Store.builtin_spec_is_eq s8 e_v26 (by rw [he_v26]; rfl) h_v24 h_v25 hinv8 h64 as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 dropping h_v24 h_v25 he_v26 hinv8 e_v26 s8 v24 v25
  step as ⟨e_v27, he_v27⟩
  store_step with Store.builtin_spec_len s9 e_v27 (by rw [he_v27]; rfl) h_v16 hinv9 h64 as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 h_v26 dropping he_v27 hinv9 e_v27 s9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by rfl) hinv10 h64 as ⟨v28, s11, hinv11, h_v28⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 h_v26 h_v27 dropping hinv10 s10
  step as ⟨e_v29, he_v29⟩
  store_step with Store.builtin_spec_is_eq s11 e_v29 (by rw [he_v29]; rfl) h_v27 h_v28 hinv11 h64 as ⟨v29, s12, hinv12, h_v29⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 h_v26 dropping h_v27 h_v28 he_v29 hinv11 e_v29 s11 v27 v28
  step as ⟨e_v30, he_v30⟩
  store_step with Store.builtin_spec_and s12 e_v30 (by rw [he_v30]; rfl) h_v26 h_v29 hinv12 h64 as ⟨v30, s13, hinv13, h_v30⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v23 dropping h_v26 h_v29 he_v30 hinv12 e_v30 s12 v26 v29
  step as ⟨e_v31, he_v31⟩
  store_step with Store.builtin_spec_and s13 e_v31 (by rw [he_v31]; rfl) h_v23 h_v30 hinv13 h64 as ⟨v31, s14, hinv14, h_v31⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v23 h_v30 he_v31 hinv13 e_v31 s13 v23 v30
  have h_ite_v57 := (show if_6_eo__24str_5fre_5fconsume_5frec s14 v31 v5 v19 v16 v2 v9 a2 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_6_eo__24str_5fre_5fconsume_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s14
    rcases Store.boolean_value_term h_v31 with ⟨hx_32, hbv_32⟩ | ⟨hx_32, hbv_32⟩ | ⟨hx_32, hbv_32⟩
    · ite_branch hbv_32
      step as ⟨e_v32, he_v32⟩
      store_step with Store.builtin_spec_is_str s14 e_v32 (by rw [he_v32]; rfl) h_v5 hinv14 h64 as ⟨v32, s15, hinv15, h_v32⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v31 he_v32 e_v32 v31
      store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v33, s16, hinv16, h_v33⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v32 dropping
      have h_req_v41 := (show requires_4_eo__24str_5fre_5fconsume_5frec s16 v32 v33 v5 v19 v16 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_4_eo__24str_5fre_5fconsume_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s16
        req_same v32 v33 with h_v32 h_v33 using hinv16 hG
        req_stuck h_v32 as hq_v32 using hinv16 hG
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v34, s17, hinv17, h_v34⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v32 h_v33 v32 v33
        step as ⟨e_v35, he_v35⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s17 e_v35 (by rw [he_v35]; rfl) h_v34 h_v5 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v35, s18, hinv18, h_v35⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v34 he_v35 e_v35 v34
        store_step with ih.eo__24str_5fflatten s18 v35 _ hinv18 h64 (hG.rem hrem) h_v35 as ⟨v36, s19, hinv19, h_v36⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v35 v35
        store_step with CtorSpec.eo_re_2erange.constant s19 hinv19 h64 as ⟨v37, s20, hinv20, h_v37⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v36 dropping
        store_step with Store.apply_rep s20 v37 v19 _ _ hinv20 h64 h_v37 h_v19 (by ns_tac) (by ns_tac) as ⟨v38, s21, hinv21, h_v38⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v36 dropping h_v37 v37
        store_step with Store.apply_rep s21 v38 v16 _ _ hinv21 h64 h_v38 h_v16 (by ns_tac) (by ns_tac) as ⟨v39, s22, hinv22, h_v39⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 h_v36 dropping h_v38 v38
        store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s22 v36 v39 _ _ hinv22 h64 (hG.rem hrem) h_v36 h_v39 as ⟨v40, s23, hinv23, h_v40⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v36 h_v39 v36 v39
        req_done hinv23 hG with h_v40 using hq_v32)
      store_step with h_req_v41 as ⟨v41, s24, hinv24, h_v41⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_req_v41 h_v32 h_v33 v32 v33
      have h_ite_v44 := (show if_5_eo__24str_5fre_5fconsume_5frec s24 v41 v2 v9 a2 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_5_eo__24str_5fre_5fconsume_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s24
        rcases Store.boolean_value_term h_v41 with ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩
        · ite_branch hbv_42
          store_step with ih.eo__24str_5fre_5fconsume_5frec s24 v2 v9 a2 _ _ _ hinv24 h64 (hG.rem hrem) h_v2 h_v9 h_a2 as ⟨v42, s25, hinv25, h_v42⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_a2 h_v41 v41
          ite_done hinv25 hG with (eo_ite_true_rep _ hx_42 h_v42)
        · ite_branch hbv_42
          store_step with Store.literal_boolean_spec s24 false hinv24 h64 as ⟨v43, s25, hinv25, h_v43⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v41 v41
          ite_done hinv25 hG with (eo_ite_false_rep _ hx_42 h_v43)
        · ite_branch hbv_42
          ite_stuck hinv24 hG with hx_42)
      store_step with h_ite_v44 as ⟨v44, s25, hinv25, h_v44⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_ite_v44 h_v41 v41
      ite_done hinv25 hG with (eo_ite_true_rep _ hx_32 h_v44)
    · ite_branch hbv_32
      store_step with CtorSpec.eo_str_2ein_5fre.constant s14 hinv14 h64 as ⟨v45, s15, hinv15, h_v45⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v19 dropping h_v31 v31
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v46, s16, hinv16, h_v46⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v19 h_v45 dropping
      store_step with Store.apply_rep s16 v46 v5 _ _ hinv16 h64 h_v46 h_v5 (by ns_tac) (by ns_tac) as ⟨v47, s17, hinv17, h_v47⟩ growing hG carrying h_v2 h_v9 h_v16 h_v19 h_v45 dropping h_v46 h_v5 hinv16 s16 v46 v5
      store_step with Store.apply_rep s17 v47 v2 _ _ hinv17 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s18, hinv18, h_v48⟩ growing hG carrying h_v9 h_v16 h_v19 h_v45 dropping h_v2 h_v47 hinv17 s17 v2 v47
      store_step with Store.apply_rep s18 v45 v48 _ _ hinv18 h64 h_v45 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s19, hinv19, h_v49⟩ growing hG carrying h_v9 h_v16 h_v19 dropping h_v45 h_v48 hinv18 s18 v45 v48
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s19 hinv19 h64 as ⟨v50, s20, hinv20, h_v50⟩ growing hG carrying h_v9 h_v16 h_v19 h_v49 dropping hinv19 s19
      store_step with CtorSpec.eo_re_2erange.constant s20 hinv20 h64 as ⟨v51, s21, hinv21, h_v51⟩ growing hG carrying h_v9 h_v16 h_v19 h_v49 h_v50 dropping hinv20 s20
      store_step with Store.apply_rep s21 v51 v19 _ _ hinv21 h64 h_v51 h_v19 (by ns_tac) (by ns_tac) as ⟨v52, s22, hinv22, h_v52⟩ growing hG carrying h_v9 h_v16 h_v49 h_v50 dropping h_v19 h_v51 hinv21 s21 v19 v51
      store_step with Store.apply_rep s22 v52 v16 _ _ hinv22 h64 h_v52 h_v16 (by ns_tac) (by ns_tac) as ⟨v53, s23, hinv23, h_v53⟩ growing hG carrying h_v9 h_v49 h_v50 dropping h_v16 h_v52 hinv22 s22 v16 v52
      store_step with Store.apply_rep s23 v50 v53 _ _ hinv23 h64 h_v50 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s24, hinv24, h_v54⟩ growing hG carrying h_v9 h_v49 dropping h_v50 h_v53 hinv23 s23 v50 v53
      store_step with Store.apply_rep s24 v54 v9 _ _ hinv24 h64 h_v54 h_v9 (by ns_tac) (by ns_tac) as ⟨v55, s25, hinv25, h_v55⟩ growing hG carrying h_v49 dropping h_v54 h_v9 hinv24 s24 v54 v9
      store_step with Store.apply_rep s25 v49 v55 _ _ hinv25 h64 h_v49 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s26, hinv26, h_v56⟩ growing hG carrying dropping h_v49 h_v55 hinv25 s25 v49 v55
      ite_done hinv26 hG with (eo_ite_false_rep _ hx_32 h_v56)
    · ite_branch hbv_32
      ite_stuck hinv14 hG with hx_32)
  store_step with h_ite_v57 as ⟨v57, s15, hinv15, h_v57⟩ growing hG carrying dropping h_ite_v57 h_v16 h_v19 h_v2 h_v31 h_v5 h_v9 hinv14 s14 v16 v19 v2 v31 v5 v9
  case_done hinv15 hG with h_v57 in EoCases.__str_re_consume_rec.case_2 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19

/-- Case 2 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_3_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_3
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_3
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_3
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_3
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_3
  store_step with CtorSpec.eo_re_2eallchar.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  pat_same v12 v14 with h_v12 h_v14 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_3
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_len s3 e_v15 (by rw [he_v15]; rfl) h_v5 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 dropping h_v12 h_v14 he_v15 hinv3 e_v15 s3 v12 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v15 dropping hinv4 s4
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_is_eq s5 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 dropping h_v15 h_v16 he_v17 hinv5 e_v17 s5 v15 v16
  have h_ite_v29 := (show if_8_eo__24str_5fre_5fconsume_5frec s6 v17 v2 v9 a2 v5 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_8_eo__24str_5fre_5fconsume_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v17 with ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩
    · ite_branch hbv_18
      store_step with ih.eo__24str_5fre_5fconsume_5frec s6 v2 v9 a2 _ _ _ hinv6 h64 (hG.rem hrem) h_v2 h_v9 h_a2 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v5 h_v9 dropping h_a2 h_v17 v17
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_18 h_v18)
    · ite_branch hbv_18
      store_step with CtorSpec.eo_str_2ein_5fre.constant s6 hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v2 h_v5 h_v9 dropping h_v17 v17
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v20, s8, hinv8, h_v20⟩ growing hG carrying h_v2 h_v5 h_v9 h_v19 dropping
      store_step with Store.apply_rep s8 v20 v5 _ _ hinv8 h64 h_v20 h_v5 (by ns_tac) (by ns_tac) as ⟨v21, s9, hinv9, h_v21⟩ growing hG carrying h_v2 h_v9 h_v19 dropping h_v20 h_v5 hinv8 s8 v20 v5
      store_step with Store.apply_rep s9 v21 v2 _ _ hinv9 h64 h_v21 h_v2 (by ns_tac) (by ns_tac) as ⟨v22, s10, hinv10, h_v22⟩ growing hG carrying h_v9 h_v19 dropping h_v2 h_v21 hinv9 s9 v2 v21
      store_step with Store.apply_rep s10 v19 v22 _ _ hinv10 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s11, hinv11, h_v23⟩ growing hG carrying h_v9 dropping h_v19 h_v22 hinv10 s10 v19 v22
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s11 hinv11 h64 as ⟨v24, s12, hinv12, h_v24⟩ growing hG carrying h_v9 h_v23 dropping hinv11 s11
      store_step with CtorSpec.eo_re_2eallchar.constant s12 hinv12 h64 as ⟨v25, s13, hinv13, h_v25⟩ growing hG carrying h_v9 h_v23 h_v24 dropping hinv12 s12
      store_step with Store.apply_rep s13 v24 v25 _ _ hinv13 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s14, hinv14, h_v26⟩ growing hG carrying h_v9 h_v23 dropping h_v24 h_v25 hinv13 s13 v24 v25
      store_step with Store.apply_rep s14 v26 v9 _ _ hinv14 h64 h_v26 h_v9 (by ns_tac) (by ns_tac) as ⟨v27, s15, hinv15, h_v27⟩ growing hG carrying h_v23 dropping h_v26 h_v9 hinv14 s14 v26 v9
      store_step with Store.apply_rep s15 v23 v27 _ _ hinv15 h64 h_v23 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s16, hinv16, h_v28⟩ growing hG carrying dropping h_v23 h_v27 hinv15 s15 v23 v27
      ite_done hinv16 hG with (eo_ite_false_rep _ hx_18 h_v28)
    · ite_branch hbv_18
      ite_stuck hinv6 hG with hx_18)
  store_step with h_ite_v29 as ⟨v29, s7, hinv7, h_v29⟩ growing hG carrying dropping h_ite_v29 h_v17 h_v2 h_v5 h_v9 hinv6 s6 v17 v2 v5 v9
  case_done hinv7 hG with h_v29 in EoCases.__str_re_consume_rec.case_3 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 3 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_3_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_3_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_3
  · simp only [ite_true]
    exact case_3_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

set_option maxHeartbeats 3120000 in
theorem case_4_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_4_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_4
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_4
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_4
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_4
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_4
  store_step with CtorSpec.eo_re_2e_2a.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v15 h_v16 dropping h_v11 h_v12 h_v13 hinv2 s2 v11 v12 v13
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_4
  pat_unapply h_a2 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_4
  pat_unapply h_v19 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_4
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v22 h_v23 dropping h_a2 h_v15 h_v17 h_v19 hinv3 s3 v15 v17 v19
  pat_same v22 v24 with h_v22 h_v24 using hinv4 else hinv4 hG in EoCases.__str_re_consume_rec.case_4
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v22 h_v24 hinv4 s4 v22 v24
  store_step with Store.apply_rep s5 v25 v5 _ _ hinv5 h64 h_v25 h_v5 (by ns_tac) (by ns_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v25 hinv5 s5 v25
  store_step with Store.apply_rep s6 v26 v2 _ _ hinv6 h64 h_v26 h_v2 (by ns_tac) (by ns_tac) as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v26 hinv6 s6 v26
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v27 dropping hinv7 s7
  store_step with Store.apply_rep s8 v28 v23 _ _ hinv8 h64 h_v28 h_v23 (by ns_tac) (by ns_tac) as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v27 dropping h_v28 hinv8 s8 v28
  store_step with Store.apply_rep s9 v29 v20 _ _ hinv9 h64 h_v29 h_v20 (by ns_tac) (by ns_tac) as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v27 dropping h_v29 hinv9 s9 v29
  store_step with ih.eo__24str_5fre_5fconsume_5frec s10 v27 v16 v30 _ _ _ hinv10 h64 (hG.rem hrem) h_v27 h_v16 h_v30 as ⟨v31, s11, hinv11, h_v31⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v27 h_v30 hinv10 s10 v27 v30
  store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v32, s12, hinv12, h_v32⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v31 dropping hinv11 s11
  step as ⟨e_v33, he_v33⟩
  store_step with Store.builtin_spec_eq s12 e_v33 (by rw [he_v33]; rfl) h_v31 h_v32 hinv12 h64 as ⟨v33, s13, hinv13, h_v33⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v31 h_v32 he_v33 hinv12 e_v33 s12 v31 v32
  have h_ite_v124 := (show if_16_eo__24str_5fre_5fconsume_5frec s13 v33 v5 v2 v23 v20 v9 v16 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_16_eo__24str_5fre_5fconsume_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s13
    rcases Store.boolean_value_term h_v33 with ⟨hx_34, hbv_34⟩ | ⟨hx_34, hbv_34⟩ | ⟨hx_34, hbv_34⟩
    · ite_branch hbv_34
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v34, s14, hinv14, h_v34⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v33 v33
      store_step with Store.apply_rep s14 v34 v5 _ _ hinv14 h64 h_v34 h_v5 (by ns_tac) (by ns_tac) as ⟨v35, s15, hinv15, h_v35⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v34 v34
      store_step with Store.apply_rep s15 v35 v2 _ _ hinv15 h64 h_v35 h_v2 (by ns_tac) (by ns_tac) as ⟨v36, s16, hinv16, h_v36⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v35 v35
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v37, s17, hinv17, h_v37⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v36 dropping
      store_step with Store.apply_rep s17 v37 v23 _ _ hinv17 h64 h_v37 h_v23 (by ns_tac) (by ns_tac) as ⟨v38, s18, hinv18, h_v38⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v36 dropping h_v37 v37
      store_step with Store.apply_rep s18 v38 v20 _ _ hinv18 h64 h_v38 h_v20 (by ns_tac) (by ns_tac) as ⟨v39, s19, hinv19, h_v39⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v36 dropping h_v38 v38
      store_step with ih.eo__24str_5fre_5fconsume_5frec s19 v36 v9 v39 _ _ _ hinv19 h64 (hG.rem hrem) h_v36 h_v9 h_v39 as ⟨v40, s20, hinv20, h_v40⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v36 h_v39 v36 v39
      ite_done hinv20 hG with (eo_ite_true_rep _ hx_34 h_v40)
    · ite_branch hbv_34
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v33 v33
      store_step with Store.apply_rep s14 v41 v5 _ _ hinv14 h64 h_v41 h_v5 (by ns_tac) (by ns_tac) as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v41 v41
      store_step with Store.apply_rep s15 v42 v2 _ _ hinv15 h64 h_v42 h_v2 (by ns_tac) (by ns_tac) as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v42 hinv15 s15 v42
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v43 dropping hinv16 s16
      store_step with Store.apply_rep s17 v44 v23 _ _ hinv17 h64 h_v44 h_v23 (by ns_tac) (by ns_tac) as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v43 dropping h_v44 hinv17 s17 v44
      store_step with Store.apply_rep s18 v45 v20 _ _ hinv18 h64 h_v45 h_v20 (by ns_tac) (by ns_tac) as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v43 dropping h_v45 hinv18 s18 v45
      store_step with ih.eo__24str_5fre_5fconsume_5frec s19 v43 v16 v46 _ _ _ hinv19 h64 (hG.rem hrem) h_v43 h_v16 h_v46 as ⟨v47, s20, hinv20, h_v47⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v43 h_v46 hinv19 s19 v43 v46
      store_step with ih.eo__24str_5fmembership_5fre s20 v47 _ hinv20 h64 (hG.rem hrem) h_v47 as ⟨v48, s21, hinv21, h_v48⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v47 hinv20 s20 v47
      store_step with CtorSpec.eo_str_2eto_5fre.constant s21 hinv21 h64 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v48 dropping hinv21 s21
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s22 _ _ rfl hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v48 h_v49 dropping hinv22 s22
      store_step with Store.apply_rep s23 v49 v50 _ _ hinv23 h64 h_v49 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v48 dropping h_v49 h_v50 hinv23 s23 v49 v50
      step as ⟨e_v52, he_v52⟩
      store_step with Store.builtin_spec_eq s24 e_v52 (by rw [he_v52]; rfl) h_v48 h_v51 hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v48 h_v51 he_v52 hinv24 e_v52 s24 v48 v51
      have h_ite_v123 := (show if_14_eo__24str_5fre_5fconsume_5frec s25 v52 v5 v2 v23 v20 v9 v16 ⦃ r s' => s'.Inv ∧ s25.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_14_eo__24str_5fre_5fconsume_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s25
        rcases Store.boolean_value_term h_v52 with ⟨hx_53, hbv_53⟩ | ⟨hx_53, hbv_53⟩ | ⟨hx_53, hbv_53⟩
        · ite_branch hbv_53
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v52 v52
          store_step with Store.apply_rep s26 v53 v5 _ _ hinv26 h64 h_v53 h_v5 (by ns_tac) (by ns_tac) as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v53 v53
          store_step with Store.apply_rep s27 v54 v2 _ _ hinv27 h64 h_v54 h_v2 (by ns_tac) (by ns_tac) as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v54 v54
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v56, s29, hinv29, h_v56⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v55 dropping
          store_step with Store.apply_rep s29 v56 v23 _ _ hinv29 h64 h_v56 h_v23 (by ns_tac) (by ns_tac) as ⟨v57, s30, hinv30, h_v57⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v55 dropping h_v56 v56
          store_step with Store.apply_rep s30 v57 v20 _ _ hinv30 h64 h_v57 h_v20 (by ns_tac) (by ns_tac) as ⟨v58, s31, hinv31, h_v58⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v55 dropping h_v57 v57
          store_step with ih.eo__24str_5fre_5fconsume_5frec s31 v55 v9 v58 _ _ _ hinv31 h64 (hG.rem hrem) h_v55 h_v9 h_v58 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v55 h_v58 v55 v58
          store_step with Store.literal_boolean_spec s32 false hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v59 dropping
          step as ⟨e_v61, he_v61⟩
          store_step with Store.builtin_spec_is_eq s33 e_v61 (by rw [he_v61]; rfl) h_v59 h_v60 hinv33 h64 as ⟨v61, s34, hinv34, h_v61⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v59 h_v60 he_v61 e_v61 v59 v60
          have h_ite_v111 := (show if_13_eo__24str_5fre_5fconsume_5frec s34 v61 v5 v2 v23 v20 v16 v9 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_13_eo__24str_5fre_5fconsume_5frec
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s34
            rcases Store.boolean_value_term h_v61 with ⟨hx_62, hbv_62⟩ | ⟨hx_62, hbv_62⟩ | ⟨hx_62, hbv_62⟩
            · ite_branch hbv_62
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v62, s35, hinv35, h_v62⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v61 v61
              store_step with Store.apply_rep s35 v62 v5 _ _ hinv35 h64 h_v62 h_v5 (by ns_tac) (by ns_tac) as ⟨v63, s36, hinv36, h_v63⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v62 v62
              store_step with Store.apply_rep s36 v63 v2 _ _ hinv36 h64 h_v63 h_v2 (by ns_tac) (by ns_tac) as ⟨v64, s37, hinv37, h_v64⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v63 v63
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v65, s38, hinv38, h_v65⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 dropping
              store_step with Store.apply_rep s38 v65 v5 _ _ hinv38 h64 h_v65 h_v5 (by ns_tac) (by ns_tac) as ⟨v66, s39, hinv39, h_v66⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 dropping h_v65 v65
              store_step with Store.apply_rep s39 v66 v2 _ _ hinv39 h64 h_v66 h_v2 (by ns_tac) (by ns_tac) as ⟨v67, s40, hinv40, h_v67⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 dropping h_v66 v66
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v68, s41, hinv41, h_v68⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 h_v67 dropping
              store_step with Store.apply_rep s41 v68 v23 _ _ hinv41 h64 h_v68 h_v23 (by ns_tac) (by ns_tac) as ⟨v69, s42, hinv42, h_v69⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 h_v67 dropping h_v68 v68
              store_step with Store.apply_rep s42 v69 v20 _ _ hinv42 h64 h_v69 h_v20 (by ns_tac) (by ns_tac) as ⟨v70, s43, hinv43, h_v70⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 h_v67 dropping h_v69 v69
              store_step with ih.eo__24str_5fre_5fconsume_5frec s43 v67 v16 v70 _ _ _ hinv43 h64 (hG.rem hrem) h_v67 h_v16 h_v70 as ⟨v71, s44, hinv44, h_v71⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 dropping h_v67 h_v70 v67 v70
              store_step with ih.eo__24str_5fmembership_5fstr s44 v71 _ hinv44 h64 (hG.rem hrem) h_v71 as ⟨v72, s45, hinv45, h_v72⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v64 dropping h_v71 v71
              step as ⟨e_v73, he_v73⟩
              store_step with Store.builtin_spec_eq s45 e_v73 (by rw [he_v73]; rfl) h_v64 h_v72 hinv45 h64 as ⟨v73, s46, hinv46, h_v73⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v64 h_v72 he_v73 e_v73 v64 v72
              have h_ite_v99 := (show if_11_eo__24str_5fre_5fconsume_5frec s46 v73 v5 v2 v16 v9 v23 v20 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_11_eo__24str_5fre_5fconsume_5frec
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s46
                rcases Store.boolean_value_term h_v73 with ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩
                · ite_branch hbv_74
                  store_step with CtorSpec.eo_str_2ein_5fre.constant s46 hinv46 h64 as ⟨v74, s47, hinv47, h_v74⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v73 v73
                  store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v75, s48, hinv48, h_v75⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v74 dropping
                  store_step with Store.apply_rep s48 v75 v5 _ _ hinv48 h64 h_v75 h_v5 (by ns_tac) (by ns_tac) as ⟨v76, s49, hinv49, h_v76⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v74 dropping h_v75 v75
                  store_step with Store.apply_rep s49 v76 v2 _ _ hinv49 h64 h_v76 h_v2 (by ns_tac) (by ns_tac) as ⟨v77, s50, hinv50, h_v77⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v74 dropping h_v76 v76
                  store_step with Store.apply_rep s50 v74 v77 _ _ hinv50 h64 h_v74 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s51, hinv51, h_v78⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v74 h_v77 v74 v77
                  store_step with CtorSpec.eo_re_2e_2b_2b.constant s51 hinv51 h64 as ⟨v79, s52, hinv52, h_v79⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v78 dropping
                  store_step with CtorSpec.eo_re_2e_2a.constant s52 hinv52 h64 as ⟨v80, s53, hinv53, h_v80⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v78 h_v79 dropping
                  store_step with Store.apply_rep s53 v80 v16 _ _ hinv53 h64 h_v80 h_v16 (by ns_tac) (by ns_tac) as ⟨v81, s54, hinv54, h_v81⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v78 h_v79 dropping h_v80 v80
                  store_step with Store.apply_rep s54 v79 v81 _ _ hinv54 h64 h_v79 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s55, hinv55, h_v82⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v78 dropping h_v79 h_v81 v79 v81
                  store_step with Store.apply_rep s55 v82 v9 _ _ hinv55 h64 h_v82 h_v9 (by ns_tac) (by ns_tac) as ⟨v83, s56, hinv56, h_v83⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v78 dropping h_v82 v82
                  store_step with Store.apply_rep s56 v78 v83 _ _ hinv56 h64 h_v78 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s57, hinv57, h_v84⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v78 h_v83 v78 v83
                  ite_done hinv57 hG with (eo_ite_true_rep _ hx_74 h_v84)
                · ite_branch hbv_74
                  store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v85, s47, hinv47, h_v85⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v73 v73
                  store_step with Store.apply_rep s47 v85 v5 _ _ hinv47 h64 h_v85 h_v5 (by ns_tac) (by ns_tac) as ⟨v86, s48, hinv48, h_v86⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v85 v85
                  store_step with Store.apply_rep s48 v86 v2 _ _ hinv48 h64 h_v86 h_v2 (by ns_tac) (by ns_tac) as ⟨v87, s49, hinv49, h_v87⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 dropping h_v86 hinv48 s48 v86
                  store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v88, s50, hinv50, h_v88⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v23 h_v87 dropping hinv49 s49
                  store_step with Store.apply_rep s50 v88 v23 _ _ hinv50 h64 h_v88 h_v23 (by ns_tac) (by ns_tac) as ⟨v89, s51, hinv51, h_v89⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v87 dropping h_v23 h_v88 hinv50 s50 v23 v88
                  store_step with Store.apply_rep s51 v89 v20 _ _ hinv51 h64 h_v89 h_v20 (by ns_tac) (by ns_tac) as ⟨v90, s52, hinv52, h_v90⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v87 dropping h_v89 hinv51 s51 v89
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s52 v87 v16 v90 _ _ _ hinv52 h64 (hG.rem hrem) h_v87 h_v16 h_v90 as ⟨v91, s53, hinv53, h_v91⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 dropping h_v87 h_v90 hinv52 s52 v87 v90
                  store_step with ih.eo__24str_5fmembership_5fstr s53 v91 _ hinv53 h64 (hG.rem hrem) h_v91 as ⟨v92, s54, hinv54, h_v92⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 dropping h_v91 hinv53 s53 v91
                  store_step with CtorSpec.eo_re_2e_2b_2b.constant s54 hinv54 h64 as ⟨v93, s55, hinv55, h_v93⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v92 dropping hinv54 s54
                  store_step with CtorSpec.eo_re_2e_2a.constant s55 hinv55 h64 as ⟨v94, s56, hinv56, h_v94⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v92 h_v93 dropping hinv55 s55
                  store_step with Store.apply_rep s56 v94 v16 _ _ hinv56 h64 h_v94 h_v16 (by ns_tac) (by ns_tac) as ⟨v95, s57, hinv57, h_v95⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v92 h_v93 dropping h_v94 hinv56 s56 v94
                  store_step with Store.apply_rep s57 v93 v95 _ _ hinv57 h64 h_v93 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s58, hinv58, h_v96⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v92 dropping h_v93 h_v95 hinv57 s57 v93 v95
                  store_step with Store.apply_rep s58 v96 v9 _ _ hinv58 h64 h_v96 h_v9 (by ns_tac) (by ns_tac) as ⟨v97, s59, hinv59, h_v97⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v20 h_v92 dropping h_v96 hinv58 s58 v96
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s59 v92 v97 v20 _ _ _ hinv59 h64 (hG.rem hrem) h_v92 h_v97 h_v20 as ⟨v98, s60, hinv60, h_v98⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v20 h_v92 h_v97 hinv59 s59 v20 v92 v97
                  ite_done hinv60 hG with (eo_ite_false_rep _ hx_74 h_v98)
                · ite_branch hbv_74
                  ite_stuck hinv46 hG with hx_74)
              store_step with h_ite_v99 as ⟨v99, s47, hinv47, h_v99⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_ite_v99 h_v20 h_v23 h_v73 hinv46 s46 v20 v23 v73
              ite_done hinv47 hG with (eo_ite_true_rep _ hx_62 h_v99)
            · ite_branch hbv_62
              store_step with CtorSpec.eo_str_2ein_5fre.constant s34 hinv34 h64 as ⟨v100, s35, hinv35, h_v100⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v20 h_v23 h_v61 v20 v23 v61
              store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v101, s36, hinv36, h_v101⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v100 dropping
              store_step with Store.apply_rep s36 v101 v5 _ _ hinv36 h64 h_v101 h_v5 (by ns_tac) (by ns_tac) as ⟨v102, s37, hinv37, h_v102⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v100 dropping h_v101 v101
              store_step with Store.apply_rep s37 v102 v2 _ _ hinv37 h64 h_v102 h_v2 (by ns_tac) (by ns_tac) as ⟨v103, s38, hinv38, h_v103⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v100 dropping h_v102 hinv37 s37 v102
              store_step with Store.apply_rep s38 v100 v103 _ _ hinv38 h64 h_v100 h_v103 (by ns_tac) (by ns_tac) as ⟨v104, s39, hinv39, h_v104⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v100 h_v103 hinv38 s38 v100 v103
              store_step with CtorSpec.eo_re_2e_2b_2b.constant s39 hinv39 h64 as ⟨v105, s40, hinv40, h_v105⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v104 dropping hinv39 s39
              store_step with CtorSpec.eo_re_2e_2a.constant s40 hinv40 h64 as ⟨v106, s41, hinv41, h_v106⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v104 h_v105 dropping hinv40 s40
              store_step with Store.apply_rep s41 v106 v16 _ _ hinv41 h64 h_v106 h_v16 (by ns_tac) (by ns_tac) as ⟨v107, s42, hinv42, h_v107⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v104 h_v105 dropping h_v106 hinv41 s41 v106
              store_step with Store.apply_rep s42 v105 v107 _ _ hinv42 h64 h_v105 h_v107 (by ns_tac) (by ns_tac) as ⟨v108, s43, hinv43, h_v108⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v104 dropping h_v105 h_v107 hinv42 s42 v105 v107
              store_step with Store.apply_rep s43 v108 v9 _ _ hinv43 h64 h_v108 h_v9 (by ns_tac) (by ns_tac) as ⟨v109, s44, hinv44, h_v109⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v104 dropping h_v108 hinv43 s43 v108
              store_step with Store.apply_rep s44 v104 v109 _ _ hinv44 h64 h_v104 h_v109 (by ns_tac) (by ns_tac) as ⟨v110, s45, hinv45, h_v110⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v104 h_v109 hinv44 s44 v104 v109
              ite_done hinv45 hG with (eo_ite_false_rep _ hx_62 h_v110)
            · ite_branch hbv_62
              ite_stuck hinv34 hG with hx_62)
          store_step with h_ite_v111 as ⟨v111, s35, hinv35, h_v111⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_ite_v111 h_v20 h_v23 h_v61 v20 v23 v61
          ite_done hinv35 hG with (eo_ite_true_rep _ hx_53 h_v111)
        · ite_branch hbv_53
          store_step with CtorSpec.eo_str_2ein_5fre.constant s25 hinv25 h64 as ⟨v112, s26, hinv26, h_v112⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v20 h_v23 h_v52 v20 v23 v52
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v113, s27, hinv27, h_v113⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v112 dropping
          store_step with Store.apply_rep s27 v113 v5 _ _ hinv27 h64 h_v113 h_v5 (by ns_tac) (by ns_tac) as ⟨v114, s28, hinv28, h_v114⟩ growing hG carrying h_v2 h_v9 h_v16 h_v112 dropping h_v113 h_v5 hinv27 s27 v113 v5
          store_step with Store.apply_rep s28 v114 v2 _ _ hinv28 h64 h_v114 h_v2 (by ns_tac) (by ns_tac) as ⟨v115, s29, hinv29, h_v115⟩ growing hG carrying h_v9 h_v16 h_v112 dropping h_v114 h_v2 hinv28 s28 v114 v2
          store_step with Store.apply_rep s29 v112 v115 _ _ hinv29 h64 h_v112 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s30, hinv30, h_v116⟩ growing hG carrying h_v9 h_v16 dropping h_v112 h_v115 hinv29 s29 v112 v115
          store_step with CtorSpec.eo_re_2e_2b_2b.constant s30 hinv30 h64 as ⟨v117, s31, hinv31, h_v117⟩ growing hG carrying h_v9 h_v16 h_v116 dropping hinv30 s30
          store_step with CtorSpec.eo_re_2e_2a.constant s31 hinv31 h64 as ⟨v118, s32, hinv32, h_v118⟩ growing hG carrying h_v9 h_v16 h_v116 h_v117 dropping hinv31 s31
          store_step with Store.apply_rep s32 v118 v16 _ _ hinv32 h64 h_v118 h_v16 (by ns_tac) (by ns_tac) as ⟨v119, s33, hinv33, h_v119⟩ growing hG carrying h_v9 h_v116 h_v117 dropping h_v118 h_v16 hinv32 s32 v118 v16
          store_step with Store.apply_rep s33 v117 v119 _ _ hinv33 h64 h_v117 h_v119 (by ns_tac) (by ns_tac) as ⟨v120, s34, hinv34, h_v120⟩ growing hG carrying h_v9 h_v116 dropping h_v117 h_v119 hinv33 s33 v117 v119
          store_step with Store.apply_rep s34 v120 v9 _ _ hinv34 h64 h_v120 h_v9 (by ns_tac) (by ns_tac) as ⟨v121, s35, hinv35, h_v121⟩ growing hG carrying h_v116 dropping h_v120 h_v9 hinv34 s34 v120 v9
          store_step with Store.apply_rep s35 v116 v121 _ _ hinv35 h64 h_v116 h_v121 (by ns_tac) (by ns_tac) as ⟨v122, s36, hinv36, h_v122⟩ growing hG carrying dropping h_v116 h_v121 hinv35 s35 v116 v121
          ite_done hinv36 hG with (eo_ite_false_rep _ hx_53 h_v122)
        · ite_branch hbv_53
          ite_stuck hinv25 hG with hx_53)
      store_step with h_ite_v123 as ⟨v123, s26, hinv26, h_v123⟩ growing hG carrying dropping h_ite_v123 h_v16 h_v2 h_v20 h_v23 h_v5 h_v52 h_v9 hinv25 s25 v16 v2 v20 v23 v5 v52 v9
      ite_done hinv26 hG with (eo_ite_false_rep _ hx_34 h_v123)
    · ite_branch hbv_34
      ite_stuck hinv13 hG with hx_34)
  store_step with h_ite_v124 as ⟨v124, s14, hinv14, h_v124⟩ growing hG carrying dropping h_ite_v124 h_v16 h_v2 h_v20 h_v23 h_v33 h_v5 h_v9 hinv13 s13 v16 v2 v20 v23 v33 v5 v9
  case_done hinv14 hG with h_v124 in EoCases.__str_re_consume_rec.case_4 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v19 hn_v20 hn_v22 hn_v23

/-- Case 4 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_4_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_4_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_4
  · simp only [ite_true]
    exact case_4_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_5_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_5_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_5
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_5
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_5
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_5
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_5
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_5
  store_step with CtorSpec.eo_re_2e_2a.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v5 h_v9 h_v15 h_v16 dropping h_v11 h_v12 h_v13 hinv2 s2 v11 v12 v13
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_5
  store_step with CtorSpec.eo_str_2ein_5fre.constant s3 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 dropping h_v15 h_v17 hinv3 s3 v15 v17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v18 dropping hinv4 s4
  store_step with Store.apply_rep s5 v19 v5 _ _ hinv5 h64 h_v19 h_v5 (by ns_tac) (by ns_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v9 h_v16 h_v18 dropping h_v19 h_v5 hinv5 s5 v19 v5
  store_step with Store.apply_rep s6 v20 v2 _ _ hinv6 h64 h_v20 h_v2 (by ns_tac) (by ns_tac) as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v9 h_v16 h_v18 dropping h_v2 h_v20 hinv6 s6 v2 v20
  store_step with Store.apply_rep s7 v18 v21 _ _ hinv7 h64 h_v18 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v9 h_v16 dropping h_v18 h_v21 hinv7 s7 v18 v21
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s8 hinv8 h64 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v9 h_v16 h_v22 dropping hinv8 s8
  store_step with CtorSpec.eo_re_2e_2a.constant s9 hinv9 h64 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v9 h_v16 h_v22 h_v23 dropping hinv9 s9
  store_step with Store.apply_rep s10 v24 v16 _ _ hinv10 h64 h_v24 h_v16 (by ns_tac) (by ns_tac) as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_v9 h_v22 h_v23 dropping h_v16 h_v24 hinv10 s10 v16 v24
  store_step with Store.apply_rep s11 v23 v25 _ _ hinv11 h64 h_v23 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_v9 h_v22 dropping h_v23 h_v25 hinv11 s11 v23 v25
  store_step with Store.apply_rep s12 v26 v9 _ _ hinv12 h64 h_v26 h_v9 (by ns_tac) (by ns_tac) as ⟨v27, s13, hinv13, h_v27⟩ growing hG carrying h_v22 dropping h_v26 h_v9 hinv12 s12 v26 v9
  store_step with Store.apply_rep s13 v22 v27 _ _ hinv13 h64 h_v22 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s14, hinv14, h_v28⟩ growing hG carrying dropping h_v22 h_v27 hinv13 s13 v22 v27
  case_done hinv14 hG with h_v28 in EoCases.__str_re_consume_rec.case_5 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16

/-- Case 5 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_5_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_5_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_5
  · simp only [ite_true]
    exact case_5_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_6_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_6_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_6
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_6
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_6
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_6
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_6
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_6
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with Store.apply_rep s3 v14 v5 _ _ hinv3 h64 h_v14 h_v5 (by ns_tac) (by ns_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v14 hinv3 s3 v14
  store_step with Store.apply_rep s4 v15 v2 _ _ hinv4 h64 h_v15 h_v2 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v15 hinv4 s4 v15
  store_step with ih.eo__24str_5fre_5fconsume_5frec s5 v16 v12 a2 _ _ _ hinv5 h64 (hG.rem hrem) h_v16 h_v12 h_a2 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v16 hinv5 s5 v16
  store_step with Store.literal_boolean_spec s6 false hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 h_v17 dropping hinv6 s6
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_is_eq s7 e_v19 (by rw [he_v19]; rfl) h_v17 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v17 h_v18 he_v19 hinv7 e_v19 s7 v17 v18
  have h_ite_v46 := (show if_21_eo__24str_5fre_5fconsume_5frec s8 v19 v5 v2 v12 a2 v9 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_21_eo__24str_5fre_5fconsume_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s8
    rcases Store.boolean_value_term h_v19 with ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩
    · ite_branch hbv_20
      store_step with Store.literal_boolean_spec s8 false hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v19 v19
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_20 h_v20)
    · ite_branch hbv_20
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v21, s9, hinv9, h_v21⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v19 v19
      store_step with Store.apply_rep s9 v21 v5 _ _ hinv9 h64 h_v21 h_v5 (by ns_tac) (by ns_tac) as ⟨v22, s10, hinv10, h_v22⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v21 v21
      store_step with Store.apply_rep s10 v22 v2 _ _ hinv10 h64 h_v22 h_v2 (by ns_tac) (by ns_tac) as ⟨v23, s11, hinv11, h_v23⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v22 hinv10 s10 v22
      store_step with ih.eo__24str_5fre_5fconsume_5frec s11 v23 v12 a2 _ _ _ hinv11 h64 (hG.rem hrem) h_v23 h_v12 h_a2 as ⟨v24, s12, hinv12, h_v24⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v23 hinv11 s11 v23
      store_step with ih.eo__24str_5fmembership_5fre s12 v24 _ hinv12 h64 (hG.rem hrem) h_v24 as ⟨v25, s13, hinv13, h_v25⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v24 hinv12 s12 v24
      store_step with CtorSpec.eo_str_2eto_5fre.constant s13 hinv13 h64 as ⟨v26, s14, hinv14, h_v26⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 h_v25 dropping hinv13 s13
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s14 _ _ rfl hinv14 h64 as ⟨v27, s15, hinv15, h_v27⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 h_v25 h_v26 dropping hinv14 s14
      store_step with Store.apply_rep s15 v26 v27 _ _ hinv15 h64 h_v26 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s16, hinv16, h_v28⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 h_v25 dropping h_v26 h_v27 hinv15 s15 v26 v27
      step as ⟨e_v29, he_v29⟩
      store_step with Store.builtin_spec_is_eq s16 e_v29 (by rw [he_v29]; rfl) h_v25 h_v28 hinv16 h64 as ⟨v29, s17, hinv17, h_v29⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v25 h_v28 he_v29 hinv16 e_v29 s16 v25 v28
      have h_ite_v45 := (show if_20_eo__24str_5fre_5fconsume_5frec s17 v29 v5 v2 v12 a2 v9 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_20_eo__24str_5fre_5fconsume_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s17
        rcases Store.boolean_value_term h_v29 with ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩
        · ite_branch hbv_30
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v30, s18, hinv18, h_v30⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v29 v29
          store_step with Store.apply_rep s18 v30 v5 _ _ hinv18 h64 h_v30 h_v5 (by ns_tac) (by ns_tac) as ⟨v31, s19, hinv19, h_v31⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v30 v30
          store_step with Store.apply_rep s19 v31 v2 _ _ hinv19 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s20, hinv20, h_v32⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v31 v31
          store_step with ih.eo__24str_5fre_5fconsume_5frec s20 v32 v12 a2 _ _ _ hinv20 h64 (hG.rem hrem) h_v32 h_v12 h_a2 as ⟨v33, s21, hinv21, h_v33⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v32 v32
          store_step with ih.eo__24str_5fmembership_5fstr s21 v33 _ hinv21 h64 (hG.rem hrem) h_v33 as ⟨v34, s22, hinv22, h_v34⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v12 dropping h_v33 v33
          store_step with ih.eo__24str_5fre_5fconsume_5frec s22 v34 v9 a2 _ _ _ hinv22 h64 (hG.rem hrem) h_v34 h_v9 h_a2 as ⟨v35, s23, hinv23, h_v35⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_a2 h_v34 v34
          ite_done hinv23 hG with (eo_ite_true_rep _ hx_30 h_v35)
        · ite_branch hbv_30
          store_step with CtorSpec.eo_str_2ein_5fre.constant s17 hinv17 h64 as ⟨v36, s18, hinv18, h_v36⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_a2 h_v29 v29
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v37, s19, hinv19, h_v37⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v36 dropping
          store_step with Store.apply_rep s19 v37 v5 _ _ hinv19 h64 h_v37 h_v5 (by ns_tac) (by ns_tac) as ⟨v38, s20, hinv20, h_v38⟩ growing hG carrying h_v2 h_v9 h_v12 h_v36 dropping h_v37 h_v5 hinv19 s19 v37 v5
          store_step with Store.apply_rep s20 v38 v2 _ _ hinv20 h64 h_v38 h_v2 (by ns_tac) (by ns_tac) as ⟨v39, s21, hinv21, h_v39⟩ growing hG carrying h_v9 h_v12 h_v36 dropping h_v2 h_v38 hinv20 s20 v2 v38
          store_step with Store.apply_rep s21 v36 v39 _ _ hinv21 h64 h_v36 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s22, hinv22, h_v40⟩ growing hG carrying h_v9 h_v12 dropping h_v36 h_v39 hinv21 s21 v36 v39
          store_step with CtorSpec.eo_re_2e_2b_2b.constant s22 hinv22 h64 as ⟨v41, s23, hinv23, h_v41⟩ growing hG carrying h_v9 h_v12 h_v40 dropping hinv22 s22
          store_step with Store.apply_rep s23 v41 v12 _ _ hinv23 h64 h_v41 h_v12 (by ns_tac) (by ns_tac) as ⟨v42, s24, hinv24, h_v42⟩ growing hG carrying h_v9 h_v40 dropping h_v12 h_v41 hinv23 s23 v12 v41
          store_step with Store.apply_rep s24 v42 v9 _ _ hinv24 h64 h_v42 h_v9 (by ns_tac) (by ns_tac) as ⟨v43, s25, hinv25, h_v43⟩ growing hG carrying h_v40 dropping h_v42 h_v9 hinv24 s24 v42 v9
          store_step with Store.apply_rep s25 v40 v43 _ _ hinv25 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s26, hinv26, h_v44⟩ growing hG carrying dropping h_v40 h_v43 hinv25 s25 v40 v43
          ite_done hinv26 hG with (eo_ite_false_rep _ hx_30 h_v44)
        · ite_branch hbv_30
          ite_stuck hinv17 hG with hx_30)
      store_step with h_ite_v45 as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying dropping h_a2 h_ite_v45 h_v12 h_v2 h_v29 h_v5 h_v9 hinv17 s17 v12 v2 v29 v5 v9
      ite_done hinv18 hG with (eo_ite_false_rep _ hx_20 h_v45)
    · ite_branch hbv_20
      ite_stuck hinv8 hG with hx_20)
  store_step with h_ite_v46 as ⟨v46, s9, hinv9, h_v46⟩ growing hG carrying dropping h_a2 h_ite_v46 h_v12 h_v19 h_v2 h_v5 h_v9 hinv8 s8 v12 v19 v2 v5 v9
  case_done hinv9 hG with h_v46 in EoCases.__str_re_consume_rec.case_6 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 6 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_6_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_6_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_6_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_6
  · simp only [ite_true]
    exact case_6_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_7_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_7_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_7
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_7
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_7
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_7
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_re_consume_rec.case_7
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_re_consume_rec.case_7
  case_again hinv3 hG with h_a0 h_v2 h_a2 in EoCases.__str_re_consume_rec.case_7 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

/-- Case 7 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_7_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_7_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_7_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_7
  · simp only [ite_true]
    exact case_7_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_8_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_8_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_8
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_8
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_8
  store_step with CtorSpec.eo_re_2einter.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24str_5fre_5fconsume_5finter s4 a0 v9 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v9 h_a2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_a0 h_a2 h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__str_re_consume_rec.case_8 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 8 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_8_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_8_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_8_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_8
  · simp only [ite_true]
    exact case_8_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_9_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_9_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_9
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_rec.case_9
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_rec.case_9
  store_step with CtorSpec.eo_re_2eunion.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24str_5fre_5fconsume_5funion s4 a0 v9 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v9 h_a2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_a0 h_a2 h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__str_re_consume_rec.case_9 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 9 of `$str_re_consume_rec`, called behind the test of its first pattern. -/
theorem try_9_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_9_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_9_eo__24str_5fre_5fconsume_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_rec.case_9
  · simp only [ite_true]
    exact case_9_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_10_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_10_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2 = some (__str_re_consume_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_str_2ein_5fre.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with Store.apply_rep s1 v0 a0 _ _ hinv1 h64 h_v0 h_a0 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  store_step with Store.apply_rep s2 v1 a1 _ _ hinv2 h64 h_v1 h_a1 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__str_re_consume_rec.case_10 using hn_a0 hn_a1 hn_a2

theorem cases_0_0_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          ∀ d, firstSome [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] d = __str_re_consume_rec y0 y1 y2
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  group_round_step with try_0_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [] ++ [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0 hn_a1 hn_a2
  group_round_step with try_1_eo__24str_5fre_5fconsume_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hn_a1 hn_a2 hl_0
  group_round_step with try_2_eo__24str_5fre_5fconsume_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1
  group_round_step with try_3_eo__24str_5fre_5fconsume_5frec_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2
  group_round_step with try_4_eo__24str_5fre_5fconsume_5frec_spec n ih s4 a0 a1 a2 x_a0 x_a1 x_a2 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3
  group_round_step with try_5_eo__24str_5fre_5fconsume_5frec_spec n ih s5 a0 a1 a2 x_a0 x_a1 x_a2 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4
  group_round_step with try_6_eo__24str_5fre_5fconsume_5frec_spec n ih s6 a0 a1 a2 x_a0 x_a1 x_a2 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_round_step with try_7_eo__24str_5fre_5fconsume_5frec_spec n ih s7 a0 a1 a2 x_a0 x_a1 x_a2 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          ∀ d, firstSome [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] d = __str_re_consume_rec y0 y1 y2
      | core.result.Result.Ok none => EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  group_round_step with try_8_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] = [] ++ [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0 hn_a1 hn_a2
  group_round_step with try_9_eo__24str_5fre_5fconsume_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hn_a1 hn_a2 hl_8
  group_round_step with case_10_eo__24str_5fre_5fconsume_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hn_a1 hn_a2 hl_8 hl_9
  group_none hinv3 hG with ⟨hl_8, hl_9, hl_10⟩

/-- logos's `__str_re_consume_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fconsume_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_re_consume_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_consume_rec
  unfold EoCases.__str_re_consume_rec.case_0 EoCases.__str_re_consume_rec.case_1 EoCases.__str_re_consume_rec.case_2 EoCases.__str_re_consume_rec.case_3 EoCases.__str_re_consume_rec.case_4 EoCases.__str_re_consume_rec.case_5 EoCases.__str_re_consume_rec.case_6 EoCases.__str_re_consume_rec.case_7 EoCases.__str_re_consume_rec.case_8 EoCases.__str_re_consume_rec.case_9 EoCases.__str_re_consume_rec.case_10
  logos_eq

theorem step_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_re_consume_rec x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __str_re_consume_rec x_a0 x_a1 x_a2 = __str_re_consume_rec y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fconsume_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24str_5fre_5fconsume_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  body_group_round_step with cases_0_0_eo__24str_5fre_5fconsume_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] = [] ++ [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hn_a1 hn_a2
  body_group_round_step with cases_0_1_eo__24str_5fre_5fconsume_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 hbud
    split (show [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] = [EoCases.__str_re_consume_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_1 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_2 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_3 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_4 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_5 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_6 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_7 x_a0 x_a1 x_a2] ++ [EoCases.__str_re_consume_rec.case_8 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_9 x_a0 x_a1 x_a2, EoCases.__str_re_consume_rec.case_10 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 in EoCases.__str_re_consume_rec.case_0 EoCases.__str_re_consume_rec.case_1 EoCases.__str_re_consume_rec.case_2 EoCases.__str_re_consume_rec.case_3 EoCases.__str_re_consume_rec.case_4 EoCases.__str_re_consume_rec.case_5 EoCases.__str_re_consume_rec.case_6 EoCases.__str_re_consume_rec.case_7 EoCases.__str_re_consume_rec.case_8 EoCases.__str_re_consume_rec.case_9 EoCases.__str_re_consume_rec.case_10

theorem body_eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24str_5fre_5fconsume_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24str_5fre_5fconsume_5frec body_eo__24str_5fre_5fconsume_5frec_loop
  step with step_eo__24str_5fre_5fconsume_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24str_5fre_5fconsume_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fre_5fconsume_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fconsume_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5fre_5fconsume_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1112#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5fre_5fconsume_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_re_consume_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1112 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1112 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fconsume_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fconsume_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fconsume_5funion s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_union.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_union.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fconsume_5funion
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_union.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_union.case_0
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_union.case_0
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v2 v7 with h_v2 h_v7 using hinv2 else hinv2 hG in EoCases.__str_re_consume_union.case_0
  store_step with ih.eo__24str_5fre_5fconsume_5frec s2 a0 v5 a2 _ _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_a0 h_a2 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__str_re_consume_union.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_re_consume_union`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fconsume_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fconsume_5funion s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_union.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_union.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fconsume_5funion
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_union.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fconsume_5funion_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5fre_5fconsume_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fconsume_5funion s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_union.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_union.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fconsume_5funion
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume_union.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_consume_union.case_1
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_consume_union.case_1
  store_step with ih.eo__24str_5fre_5fconsume_5frec s1 a0 v5 a2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_is_eq s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  have h_ite_v40 := (show if_3_eo__24str_5fre_5fconsume_5funion s4 v9 a0 v2 a2 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24str_5fre_5fconsume_5funion
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with ih.eo__24str_5fre_5fconsume_5funion s4 a0 v2 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v9 v9
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_10 h_v10)
    · ite_branch hbv_10
      store_step with ih.eo__24str_5fre_5fconsume_5frec s4 a0 v5 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v9 v9
      store_step with ih.eo__24str_5fmembership_5fre s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v11 v11
      store_step with CtorSpec.eo_str_2eto_5fre.constant s6 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v12 dropping hinv6 s6
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s7 _ _ rfl hinv7 h64 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v12 h_v13 dropping hinv7 s7
      store_step with Store.apply_rep s8 v13 v14 _ _ hinv8 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s9, hinv9, h_v15⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v12 dropping h_v13 h_v14 hinv8 s8 v13 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_eq s9 e_v16 (by rw [he_v16]; rfl) h_v12 h_v15 hinv9 h64 as ⟨v16, s10, hinv10, h_v16⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v12 h_v15 he_v16 hinv9 e_v16 s9 v12 v15
      have h_ite_v39 := (show if_2_eo__24str_5fre_5fconsume_5funion s10 v16 a0 v2 a2 v5 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_2_eo__24str_5fre_5fconsume_5funion
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s10
        rcases Store.boolean_value_term h_v16 with ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩
        · ite_branch hbv_17
          store_step with ih.eo__24str_5fre_5fconsume_5funion s10 a0 v2 a2 _ _ _ hinv10 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v16 v16
          store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v17 dropping
          step as ⟨e_v19, he_v19⟩
          store_step with Store.builtin_spec_is_eq s12 e_v19 (by rw [he_v19]; rfl) h_v17 h_v18 hinv12 h64 as ⟨v19, s13, hinv13, h_v19⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v17 h_v18 he_v19 e_v19 v17 v18
          have h_ite_v32 := (show if_1_eo__24str_5fre_5fconsume_5funion s13 v19 a0 v5 a2 v2 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_1_eo__24str_5fre_5fconsume_5funion
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s13
            rcases Store.boolean_value_term h_v19 with ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩
            · ite_branch hbv_20
              store_step with ih.eo__24str_5fre_5fconsume_5frec s13 a0 v5 a2 _ _ _ hinv13 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v20, s14, hinv14, h_v20⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v19 v19
              ite_done hinv14 hG with (eo_ite_true_rep _ hx_20 h_v20)
            · ite_branch hbv_20
              store_step with ih.eo__24str_5fre_5fconsume_5frec s13 a0 v5 a2 _ _ _ hinv13 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v21, s14, hinv14, h_v21⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v19 v19
              store_step with ih.eo__24str_5fre_5fconsume_5funion s14 a0 v2 a2 _ _ _ hinv14 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v22, s15, hinv15, h_v22⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v21 dropping
              step as ⟨e_v23, he_v23⟩
              store_step with Store.builtin_spec_eq s15 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv15 h64 as ⟨v23, s16, hinv16, h_v23⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v21 h_v22 he_v23 e_v23 v21 v22
              have h_ite_v31 := (show if_0_eo__24str_5fre_5fconsume_5funion s16 v23 a0 v5 a2 v2 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_0_eo__24str_5fre_5fconsume_5funion
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s16
                rcases Store.boolean_value_term h_v23 with ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩
                · ite_branch hbv_24
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s16 a0 v5 a2 _ _ _ hinv16 h64 (hG.rem hrem) h_a0 h_v5 h_a2 as ⟨v24, s17, hinv17, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_v23 v23
                  ite_done hinv17 hG with (eo_ite_true_rep _ hx_24 h_v24)
                · ite_branch hbv_24
                  store_step with CtorSpec.eo_str_2ein_5fre.constant s16 hinv16 h64 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_v23 v23
                  store_step with Store.apply_rep s17 v25 a0 _ _ hinv17 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v25 v25
                  store_step with CtorSpec.eo_re_2eunion.constant s18 hinv18 h64 as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v26 dropping hinv18 s18
                  store_step with Store.apply_rep s19 v27 v5 _ _ hinv19 h64 h_v27 h_v5 (by ns_tac) (by ns_tac) as ⟨v28, s20, hinv20, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v26 dropping h_v27 hinv19 s19 v27
                  store_step with Store.apply_rep s20 v28 v2 _ _ hinv20 h64 h_v28 h_v2 (by ns_tac) (by ns_tac) as ⟨v29, s21, hinv21, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v26 dropping h_v28 hinv20 s20 v28
                  store_step with Store.apply_rep s21 v26 v29 _ _ hinv21 h64 h_v26 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s22, hinv22, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v26 h_v29 hinv21 s21 v26 v29
                  ite_done hinv22 hG with (eo_ite_false_rep _ hx_24 h_v30)
                · ite_branch hbv_24
                  ite_stuck hinv16 hG with hx_24)
              store_step with h_ite_v31 as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_ite_v31 h_v23 v23
              ite_done hinv17 hG with (eo_ite_false_rep _ hx_20 h_v31)
            · ite_branch hbv_20
              ite_stuck hinv13 hG with hx_20)
          store_step with h_ite_v32 as ⟨v32, s14, hinv14, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_ite_v32 h_v19 v19
          ite_done hinv14 hG with (eo_ite_true_rep _ hx_17 h_v32)
        · ite_branch hbv_17
          store_step with CtorSpec.eo_str_2ein_5fre.constant s10 hinv10 h64 as ⟨v33, s11, hinv11, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_v16 v16
          store_step with Store.apply_rep s11 v33 a0 _ _ hinv11 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s12, hinv12, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v33 v33
          store_step with CtorSpec.eo_re_2eunion.constant s12 hinv12 h64 as ⟨v35, s13, hinv13, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping hinv12 s12
          store_step with Store.apply_rep s13 v35 v5 _ _ hinv13 h64 h_v35 h_v5 (by ns_tac) (by ns_tac) as ⟨v36, s14, hinv14, h_v36⟩ growing hG carrying h_v2 h_v34 dropping h_v35 h_v5 hinv13 s13 v35 v5
          store_step with Store.apply_rep s14 v36 v2 _ _ hinv14 h64 h_v36 h_v2 (by ns_tac) (by ns_tac) as ⟨v37, s15, hinv15, h_v37⟩ growing hG carrying h_v34 dropping h_v2 h_v36 hinv14 s14 v2 v36
          store_step with Store.apply_rep s15 v34 v37 _ _ hinv15 h64 h_v34 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s16, hinv16, h_v38⟩ growing hG carrying dropping h_v34 h_v37 hinv15 s15 v34 v37
          ite_done hinv16 hG with (eo_ite_false_rep _ hx_17 h_v38)
        · ite_branch hbv_17
          ite_stuck hinv10 hG with hx_17)
      store_step with h_ite_v39 as ⟨v39, s11, hinv11, h_v39⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v39 h_v16 h_v2 h_v5 hinv10 s10 v16 v2 v5
      ite_done hinv11 hG with (eo_ite_false_rep _ hx_10 h_v39)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v40 as ⟨v40, s5, hinv5, h_v40⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v40 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v40 in EoCases.__str_re_consume_union.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$str_re_consume_union`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fre_5fconsume_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fre_5fconsume_5funion s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume_union.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume_union.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fre_5fconsume_5funion
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_consume_union.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fre_5fconsume_5funion_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

/-- logos's `__str_re_consume_union` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fconsume_5funion.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_re_consume_union x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_consume_union.case_0 x_a0 x_a1 x_a2, EoCases.__str_re_consume_union.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_consume_union
  unfold EoCases.__str_re_consume_union.case_0 EoCases.__str_re_consume_union.case_1
  logos_eq

theorem body_eo__24str_5fre_5fconsume_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5fre_5fconsume_5funion s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume_union x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fconsume_5funion.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24str_5fre_5fconsume_5funion
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24str_5fre_5fconsume_5funion_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with try_1_eo__24str_5fre_5fconsume_5funion_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_re_consume_union.case_0 EoCases.__str_re_consume_union.case_1

theorem eo__24str_5fre_5fconsume_5funion_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fconsume_5funion.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5fre_5fconsume_5funion
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1113#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5fre_5fconsume_5funion s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_re_consume_union x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1113 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1113 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fconsume_5funion_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fincludes_5fbase_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_base_rec.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_includes_base_rec.case_0
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_is_str s1 e_v4 (by rw [he_v4]; rfl) h_v2 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 h_v4 dropping hinv2 s2
  have h_req_v10 := (show requires_0_eo__24str_5fre_5fincludes_5fbase_5frec s3 v4 v5 v2 a0 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24str_5fre_5fincludes_5fbase_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v4 v5 with h_v4 h_v5 using hinv3 hG
    req_stuck h_v4 as hq_v4 using hinv3 hG
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v2 dropping h_v4 h_v5 hinv3 s3 v4 v5
    step as ⟨e_v7, he_v7⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s4 e_v7 (by rw [he_v7]; rfl) h_v6 h_v2 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 dropping h_v2 h_v6 he_v7 hinv4 e_v7 s4 v2 v6
    store_step with ih.eo__24str_5fflatten s5 v7 _ hinv5 h64 (hG.rem hrem) h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 dropping h_v7 hinv5 s5 v7
    store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s6 v8 a0 _ _ hinv6 h64 (hG.rem hrem) h_v8 h_a0 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_a0 h_v8 hinv6 s6 v8
    req_done hinv7 hG with h_v9 using hq_v4)
  store_step with h_req_v10 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_req_v10 h_v2 h_v4 h_v5 hinv3 s3 v2 v4 v5
  case_done hinv8 hG with h_v10 in EoCases.__str_re_includes_base_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 0 of `$str_re_includes_base_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fincludes_5fbase_5frec
  step with Store.head_is_spec s a1 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a1 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_base_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fincludes_5fbase_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_base_rec.case_1
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_includes_base_rec.case_1
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__str_re_includes_base_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 1 of `$str_re_includes_base_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fre_5fincludes_5fbase_5frec
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_base_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fre_5fincludes_5fbase_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_base_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_base_rec.case_2
  store_step with CtorSpec.eo_re_2erange.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_base_rec.case_2
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_base_rec.case_2
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_base_rec.case_2
  store_step with CtorSpec.eo_re_2erange.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_includes_base_rec.case_2
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_to_z s2 e_v14 (by rw [he_v14]; rfl) h_v5 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s3 e_v15 (by rw [he_v15]; rfl) h_v14 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v14 he_v15 hinv3 e_v15 s3 v14
  store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v15 dropping hinv4 s4
  have h_req_v64 := (show requires_9_eo__24str_5fre_5fincludes_5fbase_5frec s5 v15 v16 v2 v12 v9 v5 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_9_eo__24str_5fre_5fincludes_5fbase_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v15 v16 with h_v15 h_v16 using hinv5 hG
    req_stuck h_v15 as hq_v15 using hinv5 hG
    step as ⟨e_v17, he_v17⟩
    store_step with Store.builtin_spec_to_z s5 e_v17 (by rw [he_v17]; rfl) h_v2 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v15 h_v16 he_v17 hinv5 e_v17 s5 v15 v16
    step as ⟨e_v18, he_v18⟩
    store_step with Store.builtin_spec_is_neg s6 e_v18 (by rw [he_v18]; rfl) h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v17 he_v18 hinv6 e_v18 s6 v17
    store_step with Store.literal_boolean_spec s7 false hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v18 dropping hinv7 s7
    have h_req_v63 := (show requires_8_eo__24str_5fre_5fincludes_5fbase_5frec s8 v18 v19 v12 v9 v2 v5 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_8_eo__24str_5fre_5fincludes_5fbase_5frec
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s8
      req_same v18 v19 with h_v18 h_v19 using hinv8 hG
      req_stuck h_v18 as hq_v18 using hinv8 hG
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_to_z s8 e_v20 (by rw [he_v20]; rfl) h_v12 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v18 h_v19 he_v20 hinv8 e_v20 s8 v18 v19
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_is_neg s9 e_v21 (by rw [he_v21]; rfl) h_v20 hinv9 h64 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v20 he_v21 hinv9 e_v21 s9 v20
      store_step with Store.literal_boolean_spec s10 false hinv10 h64 as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v21 dropping hinv10 s10
      have h_req_v62 := (show requires_7_eo__24str_5fre_5fincludes_5fbase_5frec s11 v21 v22 v9 v2 v12 v5 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_7_eo__24str_5fre_5fincludes_5fbase_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s11
        req_same v21 v22 with h_v21 h_v22 using hinv11 hG
        req_stuck h_v21 as hq_v21 using hinv11 hG
        step as ⟨e_v23, he_v23⟩
        store_step with Store.builtin_spec_to_z s11 e_v23 (by rw [he_v23]; rfl) h_v9 hinv11 h64 as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v21 h_v22 he_v23 hinv11 e_v23 s11 v21 v22
        step as ⟨e_v24, he_v24⟩
        store_step with Store.builtin_spec_is_neg s12 e_v24 (by rw [he_v24]; rfl) h_v23 hinv12 h64 as ⟨v24, s13, hinv13, h_v24⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v23 he_v24 hinv12 e_v24 s12 v23
        store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v25, s14, hinv14, h_v25⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v24 dropping hinv13 s13
        have h_req_v61 := (show requires_6_eo__24str_5fre_5fincludes_5fbase_5frec s14 v24 v25 v2 v12 v5 v9 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold requires_6_eo__24str_5fre_5fincludes_5fbase_5frec
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s14
          req_same v24 v25 with h_v24 h_v25 using hinv14 hG
          req_stuck h_v24 as hq_v24 using hinv14 hG
          step as ⟨e_v26, he_v26⟩
          store_step with Store.builtin_spec_to_z s14 e_v26 (by rw [he_v26]; rfl) h_v2 hinv14 h64 as ⟨v26, s15, hinv15, h_v26⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v24 h_v25 he_v26 hinv14 e_v26 s14 v24 v25
          step as ⟨e_v27, he_v27⟩
          store_step with Store.builtin_spec_to_z s15 e_v27 (by rw [he_v27]; rfl) h_v12 hinv15 h64 as ⟨v27, s16, hinv16, h_v27⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v26 dropping he_v27 hinv15 e_v27 s15
          step as ⟨e_v28, he_v28⟩
          store_step with Store.builtin_spec_eq s16 e_v28 (by rw [he_v28]; rfl) h_v26 h_v27 hinv16 h64 as ⟨v28, s17, hinv17, h_v28⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v26 h_v27 he_v28 hinv16 e_v28 s16 v26 v27
          have h_ite_v33 := (show if_1_eo__24str_5fre_5fincludes_5fbase_5frec s17 v28 v2 v12 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_1_eo__24str_5fre_5fincludes_5fbase_5frec
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s17
            rcases Store.boolean_value_term h_v28 with ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩
            · ite_branch hbv_29
              store_step with Store.literal_boolean_spec s17 true hinv17 h64 as ⟨v29, s18, hinv18, h_v29⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v28 v28
              ite_done hinv18 hG with (eo_ite_true_rep _ hx_29 h_v29)
            · ite_branch hbv_29
              step as ⟨e_v30, he_v30⟩
              store_step with Store.builtin_spec_to_z s17 e_v30 (by rw [he_v30]; rfl) h_v2 hinv17 h64 as ⟨v30, s18, hinv18, h_v30⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v28 he_v30 e_v30 v28
              step as ⟨e_v31, he_v31⟩
              store_step with Store.builtin_spec_to_z s18 e_v31 (by rw [he_v31]; rfl) h_v12 hinv18 h64 as ⟨v31, s19, hinv19, h_v31⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v30 dropping he_v31 e_v31
              step as ⟨e_v32, he_v32⟩
              store_step with Store.builtin_spec_gt s19 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv19 h64 as ⟨v32, s20, hinv20, h_v32⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v30 h_v31 he_v32 e_v32 v30 v31
              ite_done hinv20 hG with (eo_ite_false_rep _ hx_29 h_v32)
            · ite_branch hbv_29
              ite_stuck hinv17 hG with hx_29)
          store_step with h_ite_v33 as ⟨v33, s18, hinv18, h_v33⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_ite_v33 h_v28 hinv17 s17 v28
          step as ⟨e_v34, he_v34⟩
          store_step with Store.builtin_spec_to_z s18 e_v34 (by rw [he_v34]; rfl) h_v12 hinv18 h64 as ⟨v34, s19, hinv19, h_v34⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v33 dropping he_v34 hinv18 e_v34 s18
          step as ⟨e_v35, he_v35⟩
          store_step with Store.builtin_spec_to_z s19 e_v35 (by rw [he_v35]; rfl) h_v5 hinv19 h64 as ⟨v35, s20, hinv20, h_v35⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v33 h_v34 dropping he_v35 hinv19 e_v35 s19
          step as ⟨e_v36, he_v36⟩
          store_step with Store.builtin_spec_eq s20 e_v36 (by rw [he_v36]; rfl) h_v34 h_v35 hinv20 h64 as ⟨v36, s21, hinv21, h_v36⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v33 dropping h_v34 h_v35 he_v36 hinv20 e_v36 s20 v34 v35
          have h_ite_v41 := (show if_2_eo__24str_5fre_5fincludes_5fbase_5frec s21 v36 v12 v5 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_2_eo__24str_5fre_5fincludes_5fbase_5frec
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s21
            rcases Store.boolean_value_term h_v36 with ⟨hx_37, hbv_37⟩ | ⟨hx_37, hbv_37⟩ | ⟨hx_37, hbv_37⟩
            · ite_branch hbv_37
              store_step with Store.literal_boolean_spec s21 true hinv21 h64 as ⟨v37, s22, hinv22, h_v37⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v33 dropping h_v36 v36
              ite_done hinv22 hG with (eo_ite_true_rep _ hx_37 h_v37)
            · ite_branch hbv_37
              step as ⟨e_v38, he_v38⟩
              store_step with Store.builtin_spec_to_z s21 e_v38 (by rw [he_v38]; rfl) h_v12 hinv21 h64 as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_v2 h_v5 h_v9 h_v33 dropping h_v12 h_v36 he_v38 e_v38 v12 v36
              step as ⟨e_v39, he_v39⟩
              store_step with Store.builtin_spec_to_z s22 e_v39 (by rw [he_v39]; rfl) h_v5 hinv22 h64 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_v2 h_v5 h_v9 h_v33 h_v38 dropping he_v39 e_v39
              step as ⟨e_v40, he_v40⟩
              store_step with Store.builtin_spec_gt s23 e_v40 (by rw [he_v40]; rfl) h_v38 h_v39 hinv23 h64 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_v2 h_v5 h_v9 h_v33 dropping h_v38 h_v39 he_v40 e_v40 v38 v39
              ite_done hinv24 hG with (eo_ite_false_rep _ hx_37 h_v40)
            · ite_branch hbv_37
              ite_stuck hinv21 hG with hx_37)
          store_step with h_ite_v41 as ⟨v41, s22, hinv22, h_v41⟩ growing hG carrying h_v2 h_v5 h_v9 h_v33 dropping h_ite_v41 h_v12 h_v36 hinv21 s21 v12 v36
          step as ⟨e_v42, he_v42⟩
          store_step with Store.builtin_spec_and s22 e_v42 (by rw [he_v42]; rfl) h_v33 h_v41 hinv22 h64 as ⟨v42, s23, hinv23, h_v42⟩ growing hG carrying h_v2 h_v5 h_v9 dropping h_v33 h_v41 he_v42 hinv22 e_v42 s22 v33 v41
          step as ⟨e_v43, he_v43⟩
          store_step with Store.builtin_spec_to_z s23 e_v43 (by rw [he_v43]; rfl) h_v2 hinv23 h64 as ⟨v43, s24, hinv24, h_v43⟩ growing hG carrying h_v2 h_v5 h_v9 h_v42 dropping he_v43 hinv23 e_v43 s23
          step as ⟨e_v44, he_v44⟩
          store_step with Store.builtin_spec_to_z s24 e_v44 (by rw [he_v44]; rfl) h_v9 hinv24 h64 as ⟨v44, s25, hinv25, h_v44⟩ growing hG carrying h_v2 h_v5 h_v9 h_v42 h_v43 dropping he_v44 hinv24 e_v44 s24
          step as ⟨e_v45, he_v45⟩
          store_step with Store.builtin_spec_eq s25 e_v45 (by rw [he_v45]; rfl) h_v43 h_v44 hinv25 h64 as ⟨v45, s26, hinv26, h_v45⟩ growing hG carrying h_v2 h_v5 h_v9 h_v42 dropping h_v43 h_v44 he_v45 hinv25 e_v45 s25 v43 v44
          have h_ite_v50 := (show if_3_eo__24str_5fre_5fincludes_5fbase_5frec s26 v45 v2 v9 ⦃ r s' => s'.Inv ∧ s26.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_3_eo__24str_5fre_5fincludes_5fbase_5frec
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s26
            rcases Store.boolean_value_term h_v45 with ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩
            · ite_branch hbv_46
              store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v46, s27, hinv27, h_v46⟩ growing hG carrying h_v2 h_v5 h_v9 h_v42 dropping h_v45 v45
              ite_done hinv27 hG with (eo_ite_true_rep _ hx_46 h_v46)
            · ite_branch hbv_46
              step as ⟨e_v47, he_v47⟩
              store_step with Store.builtin_spec_to_z s26 e_v47 (by rw [he_v47]; rfl) h_v2 hinv26 h64 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v5 h_v9 h_v42 dropping h_v2 h_v45 he_v47 e_v47 v2 v45
              step as ⟨e_v48, he_v48⟩
              store_step with Store.builtin_spec_to_z s27 e_v48 (by rw [he_v48]; rfl) h_v9 hinv27 h64 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v5 h_v9 h_v42 h_v47 dropping he_v48 e_v48
              step as ⟨e_v49, he_v49⟩
              store_step with Store.builtin_spec_gt s28 e_v49 (by rw [he_v49]; rfl) h_v47 h_v48 hinv28 h64 as ⟨v49, s29, hinv29, h_v49⟩ growing hG carrying h_v5 h_v9 h_v42 dropping h_v47 h_v48 he_v49 e_v49 v47 v48
              ite_done hinv29 hG with (eo_ite_false_rep _ hx_46 h_v49)
            · ite_branch hbv_46
              ite_stuck hinv26 hG with hx_46)
          store_step with h_ite_v50 as ⟨v50, s27, hinv27, h_v50⟩ growing hG carrying h_v5 h_v9 h_v42 dropping h_ite_v50 h_v2 h_v45 hinv26 s26 v2 v45
          step as ⟨e_v51, he_v51⟩
          store_step with Store.builtin_spec_and s27 e_v51 (by rw [he_v51]; rfl) h_v42 h_v50 hinv27 h64 as ⟨v51, s28, hinv28, h_v51⟩ growing hG carrying h_v5 h_v9 dropping h_v42 h_v50 he_v51 hinv27 e_v51 s27 v42 v50
          step as ⟨e_v52, he_v52⟩
          store_step with Store.builtin_spec_to_z s28 e_v52 (by rw [he_v52]; rfl) h_v9 hinv28 h64 as ⟨v52, s29, hinv29, h_v52⟩ growing hG carrying h_v5 h_v9 h_v51 dropping he_v52 hinv28 e_v52 s28
          step as ⟨e_v53, he_v53⟩
          store_step with Store.builtin_spec_to_z s29 e_v53 (by rw [he_v53]; rfl) h_v5 hinv29 h64 as ⟨v53, s30, hinv30, h_v53⟩ growing hG carrying h_v5 h_v9 h_v51 h_v52 dropping he_v53 hinv29 e_v53 s29
          step as ⟨e_v54, he_v54⟩
          store_step with Store.builtin_spec_eq s30 e_v54 (by rw [he_v54]; rfl) h_v52 h_v53 hinv30 h64 as ⟨v54, s31, hinv31, h_v54⟩ growing hG carrying h_v5 h_v9 h_v51 dropping h_v52 h_v53 he_v54 hinv30 e_v54 s30 v52 v53
          have h_ite_v59 := (show if_4_eo__24str_5fre_5fincludes_5fbase_5frec s31 v54 v9 v5 ⦃ r s' => s'.Inv ∧ s31.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_4_eo__24str_5fre_5fincludes_5fbase_5frec
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s31
            rcases Store.boolean_value_term h_v54 with ⟨hx_55, hbv_55⟩ | ⟨hx_55, hbv_55⟩ | ⟨hx_55, hbv_55⟩
            · ite_branch hbv_55
              store_step with Store.literal_boolean_spec s31 true hinv31 h64 as ⟨v55, s32, hinv32, h_v55⟩ growing hG carrying h_v5 h_v9 h_v51 dropping h_v54 v54
              ite_done hinv32 hG with (eo_ite_true_rep _ hx_55 h_v55)
            · ite_branch hbv_55
              step as ⟨e_v56, he_v56⟩
              store_step with Store.builtin_spec_to_z s31 e_v56 (by rw [he_v56]; rfl) h_v9 hinv31 h64 as ⟨v56, s32, hinv32, h_v56⟩ growing hG carrying h_v5 h_v51 dropping h_v54 h_v9 he_v56 e_v56 v54 v9
              step as ⟨e_v57, he_v57⟩
              store_step with Store.builtin_spec_to_z s32 e_v57 (by rw [he_v57]; rfl) h_v5 hinv32 h64 as ⟨v57, s33, hinv33, h_v57⟩ growing hG carrying h_v51 h_v56 dropping h_v5 he_v57 e_v57 v5
              step as ⟨e_v58, he_v58⟩
              store_step with Store.builtin_spec_gt s33 e_v58 (by rw [he_v58]; rfl) h_v56 h_v57 hinv33 h64 as ⟨v58, s34, hinv34, h_v58⟩ growing hG carrying h_v51 dropping h_v56 h_v57 he_v58 e_v58 v56 v57
              ite_done hinv34 hG with (eo_ite_false_rep _ hx_55 h_v58)
            · ite_branch hbv_55
              ite_stuck hinv31 hG with hx_55)
          store_step with h_ite_v59 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v51 dropping h_ite_v59 h_v5 h_v54 h_v9 hinv31 s31 v5 v54 v9
          step as ⟨e_v60, he_v60⟩
          store_step with Store.builtin_spec_and s32 e_v60 (by rw [he_v60]; rfl) h_v51 h_v59 hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying dropping h_v51 h_v59 he_v60 hinv32 e_v60 s32 v51 v59
          req_done hinv33 hG with h_v60 using hq_v24)
        store_step with h_req_v61 as ⟨v61, s34, hinv34, h_v61⟩ growing hG carrying dropping h_req_v61 h_v12 h_v2 h_v24 h_v25 h_v5 h_v9 hinv14 s14 v12 v2 v24 v25 v5 v9
        req_done hinv34 hG with h_v61 using hq_v21)
      store_step with h_req_v62 as ⟨v62, s35, hinv35, h_v62⟩ growing hG carrying dropping h_req_v62 h_v12 h_v2 h_v21 h_v22 h_v5 h_v9 hinv11 s11 v12 v2 v21 v22 v5 v9
      req_done hinv35 hG with h_v62 using hq_v18)
    store_step with h_req_v63 as ⟨v63, s36, hinv36, h_v63⟩ growing hG carrying dropping h_req_v63 h_v12 h_v18 h_v19 h_v2 h_v5 h_v9 hinv8 s8 v12 v18 v19 v2 v5 v9
    req_done hinv36 hG with h_v63 using hq_v15)
  store_step with h_req_v64 as ⟨v64, s37, hinv37, h_v64⟩ growing hG carrying dropping h_req_v64 h_v12 h_v15 h_v16 h_v2 h_v5 h_v9 hinv5 s5 v12 v15 v16 v2 v5 v9
  case_done hinv37 hG with h_v64 in EoCases.__str_re_includes_base_rec.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 2 of `$str_re_includes_base_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fre_5fincludes_5fbase_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2erange as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_range) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_base_rec.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_base_rec.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_base_rec.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5fre_5fincludes_5fbase_5frec
  have hG := Store.Grows.refl s
  store_step with ih.eo__24str_5fre_5fincludes_5flhs_5funion s a0 a1 _ _ hinv h64 hrem h_a0 h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_eq s2 e_v2 (by rw [he_v2]; rfl) h_v0 h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v1 he_v2 hinv2 e_v2 s2 v0 v1
  have h_ite_v15 := (show if_12_eo__24str_5fre_5fincludes_5fbase_5frec s3 v2 a0 a1 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_12_eo__24str_5fre_5fincludes_5fbase_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v2 with ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩
    · ite_branch hbv_3
      store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 dropping h_v2 v2
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_3 h_v3)
    · ite_branch hbv_3
      store_step with ih.eo__24str_5fre_5fincludes_5frhs_5finter s3 a0 a1 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_a1 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v2 v2
      store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping
      step as ⟨e_v6, he_v6⟩
      store_step with Store.builtin_spec_eq s5 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv5 h64 as ⟨v6, s6, hinv6, h_v6⟩ growing hG carrying h_a0 h_a1 dropping h_v4 h_v5 he_v6 hinv5 e_v6 s5 v4 v5
      have h_ite_v14 := (show if_11_eo__24str_5fre_5fincludes_5fbase_5frec s6 v6 a0 a1 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_11_eo__24str_5fre_5fincludes_5fbase_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
        · ite_branch hbv_7
          store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v7, s7, hinv7, h_v7⟩ growing hG carrying h_a0 h_a1 dropping h_v6 v6
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_7 h_v7)
        · ite_branch hbv_7
          store_step with ih.eo__24str_5fre_5fincludes_5flhs_5fstar s6 a0 a1 _ _ hinv6 h64 (hG.rem hrem) h_a0 h_a1 as ⟨v8, s7, hinv7, h_v8⟩ growing hG carrying dropping h_a0 h_a1 h_v6 v6
          store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v9, s8, hinv8, h_v9⟩ growing hG carrying h_v8 dropping
          step as ⟨e_v10, he_v10⟩
          store_step with Store.builtin_spec_eq s8 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv8 h64 as ⟨v10, s9, hinv9, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv8 e_v10 s8 v8 v9
          have h_ite_v13 := (show if_10_eo__24str_5fre_5fincludes_5fbase_5frec s9 v10 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_10_eo__24str_5fre_5fincludes_5fbase_5frec
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s9
            rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
            · ite_branch hbv_11
              store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v11, s10, hinv10, h_v11⟩ growing hG carrying dropping h_v10 v10
              ite_done hinv10 hG with (eo_ite_true_rep _ hx_11 h_v11)
            · ite_branch hbv_11
              store_step with Store.literal_boolean_spec s9 false hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying dropping h_v10 v10
              ite_done hinv10 hG with (eo_ite_false_rep _ hx_11 h_v12)
            · ite_branch hbv_11
              ite_stuck hinv9 hG with hx_11)
          store_step with h_ite_v13 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v10 hinv9 s9 v10
          ite_done hinv10 hG with (eo_ite_false_rep _ hx_7 h_v13)
        · ite_branch hbv_7
          ite_stuck hinv6 hG with hx_7)
      store_step with h_ite_v14 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v14 h_v6 hinv6 s6 v6
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_3 h_v14)
    · ite_branch hbv_3
      ite_stuck hinv3 hG with hx_3)
  store_step with h_ite_v15 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v15 h_v2 hinv3 s3 v2
  case_done hinv4 hG with h_v15 in EoCases.__str_re_includes_base_rec.case_3 using hn_a0 hn_a1

/-- logos's `__str_re_includes_base_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fincludes_5fbase_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_includes_base_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_includes_base_rec.case_0 x_a0 x_a1, EoCases.__str_re_includes_base_rec.case_1 x_a0 x_a1, EoCases.__str_re_includes_base_rec.case_2 x_a0 x_a1, EoCases.__str_re_includes_base_rec.case_3 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_includes_base_rec
  unfold EoCases.__str_re_includes_base_rec.case_0 EoCases.__str_re_includes_base_rec.case_1 EoCases.__str_re_includes_base_rec.case_2 EoCases.__str_re_includes_base_rec.case_3
  logos_eq

theorem body_eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fincludes_5fbase_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_includes_base_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fincludes_5fbase_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fincludes_5fbase_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with try_2_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  case_step with case_3_eo__24str_5fre_5fincludes_5fbase_5frec_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2
  body_stuck hinv4 hG using hn_a0 hn_a1 hc0 hc1 hc2 hc3 in EoCases.__str_re_includes_base_rec.case_0 EoCases.__str_re_includes_base_rec.case_1 EoCases.__str_re_includes_base_rec.case_2 EoCases.__str_re_includes_base_rec.case_3

theorem eo__24str_5fre_5fincludes_5fbase_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fincludes_5fbase_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fincludes_5fbase_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1114#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fre_5fincludes_5fbase_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_includes_base_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1114 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1114 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fincludes_5fbase_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fincludes_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fincludes_5fconcat s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_concat.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_concat.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fincludes_5fconcat
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_eq s e_v0 (by rw [he_v0]; rfl) h_a0 h_a2 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  have h_ite_v3 := (show if_0_eo__24str_5fre_5fincludes_5fconcat s1 v0 a0 a2 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fre_5fincludes_5fconcat
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 v0
      ite_done hinv2 hG with (eo_ite_true_rep _ hx_1 h_v1)
    · ite_branch hbv_1
      store_step with ih.eo__24str_5fre_5fincludes_5fbase_5frec s1 a0 a2 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a2 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 v0
      ite_done hinv2 hG with (eo_ite_false_rep _ hx_1 h_v2)
    · ite_branch hbv_1
      ite_stuck hinv1 hG with hx_1)
  store_step with h_ite_v3 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_ite_v3 h_v0 hinv1 s1 v0
  have h_ite_v9 := (show if_2_eo__24str_5fre_5fincludes_5fconcat s2 v3 a1 a3 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fre_5fincludes_5fconcat
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v3 with ⟨hx_4, hbv_4⟩ | ⟨hx_4, hbv_4⟩ | ⟨hx_4, hbv_4⟩
    · ite_branch hbv_4
      step as ⟨e_v4, he_v4⟩
      store_step with Store.builtin_spec_eq s2 e_v4 (by rw [he_v4]; rfl) h_a1 h_a3 hinv2 h64 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v3 he_v4 e_v4 v3
      have h_ite_v7 := (show if_1_eo__24str_5fre_5fincludes_5fconcat s3 v4 a1 a3 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24str_5fre_5fincludes_5fconcat
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s3
        rcases Store.boolean_value_term h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
        · ite_branch hbv_5
          store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v4 v4
          ite_done hinv4 hG with (eo_ite_true_rep _ hx_5 h_v5)
        · ite_branch hbv_5
          store_step with ih.eo__24str_5fre_5fincludes_5frec s3 a1 a3 _ _ hinv3 h64 (hG.rem hrem) h_a1 h_a3 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v4 v4
          ite_done hinv4 hG with (eo_ite_false_rep _ hx_5 h_v6)
        · ite_branch hbv_5
          ite_stuck hinv3 hG with hx_5)
      store_step with h_ite_v7 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_ite_v7 h_v4 v4
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_4 h_v7)
    · ite_branch hbv_4
      store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v3 v3
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_4 h_v8)
    · ite_branch hbv_4
      ite_stuck hinv2 hG with hx_4)
  store_step with h_ite_v9 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_ite_v9 h_v3 hinv2 s2 v3
  have h_ite_v60 := (show if_10_eo__24str_5fre_5fincludes_5fconcat s3 v9 a0 a1 a3 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_10_eo__24str_5fre_5fincludes_5fconcat
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v9 v9
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_10 h_v10)
    · ite_branch hbv_10
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v9 v9
      store_step with Store.apply_rep s4 v11 a0 _ _ hinv4 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v11 v11
      store_step with Store.apply_rep s5 v12 a1 _ _ hinv5 h64 h_v12 h_a1 (by ns_tac) (by ns_tac) as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v12 hinv5 s5 v12
      store_step with ih.eo__24re_5fis_5funbound_5fwildcard s6 v13 _ hinv6 h64 (hG.rem hrem) h_v13 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v13 hinv6 s6 v13
      have h_ite_v32 := (show if_5_eo__24str_5fre_5fincludes_5fconcat s7 v14 a0 a1 a3 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_5_eo__24str_5fre_5fincludes_5fconcat
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
        · ite_branch hbv_15
          store_step with CtorSpec.eo_re_2e_2b_2b.constant s7 hinv7 h64 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v14 v14
          store_step with Store.apply_rep s8 v15 a0 _ _ hinv8 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s9, hinv9, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v15 v15
          store_step with Store.apply_rep s9 v16 a1 _ _ hinv9 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s10, hinv10, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v16 v16
          step as ⟨e_v18, he_v18⟩
          store_step with Store.builtin_spec_eq s10 e_v18 (by rw [he_v18]; rfl) h_v17 h_a3 hinv10 h64 as ⟨v18, s11, hinv11, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v17 he_v18 e_v18 v17
          have h_ite_v30 := (show if_4_eo__24str_5fre_5fincludes_5fconcat s11 v18 a0 a1 a3 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_4_eo__24str_5fre_5fincludes_5fconcat
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s11
            rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
            · ite_branch hbv_19
              store_step with Store.literal_boolean_spec s11 true hinv11 h64 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v18 v18
              ite_done hinv12 hG with (eo_ite_true_rep _ hx_19 h_v19)
            · ite_branch hbv_19
              store_step with CtorSpec.eo_re_2e_2b_2b.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v18 v18
              store_step with Store.apply_rep s12 v20 a0 _ _ hinv12 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v20 v20
              store_step with Store.apply_rep s13 v21 a1 _ _ hinv13 h64 h_v21 h_a1 (by ns_tac) (by ns_tac) as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v21 v21
              step as ⟨e_v23, he_v23⟩
              store_step with Store.builtin_spec_eq s14 e_v23 (by rw [he_v23]; rfl) h_v22 h_a3 hinv14 h64 as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v22 he_v23 e_v23 v22
              have h_ite_v29 := (show if_3_eo__24str_5fre_5fincludes_5fconcat s15 v23 a0 a1 a3 ⦃ r s' => s'.Inv ∧ s15.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_3_eo__24str_5fre_5fincludes_5fconcat
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s15
                rcases Store.boolean_value_term h_v23 with ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩
                · ite_branch hbv_24
                  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v23 v23
                  ite_done hinv16 hG with (eo_ite_true_rep _ hx_24 h_v24)
                · ite_branch hbv_24
                  store_step with CtorSpec.eo_re_2e_2b_2b.constant s15 hinv15 h64 as ⟨v25, s16, hinv16, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v23 v23
                  store_step with Store.apply_rep s16 v25 a0 _ _ hinv16 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s17, hinv17, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v25 v25
                  store_step with Store.apply_rep s17 v26 a1 _ _ hinv17 h64 h_v26 h_a1 (by ns_tac) (by ns_tac) as ⟨v27, s18, hinv18, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v26 v26
                  store_step with ih.eo__24str_5fre_5fincludes_5frec s18 v27 a3 _ _ hinv18 h64 (hG.rem hrem) h_v27 h_a3 as ⟨v28, s19, hinv19, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v27 v27
                  ite_done hinv19 hG with (eo_ite_false_rep _ hx_24 h_v28)
                · ite_branch hbv_24
                  ite_stuck hinv15 hG with hx_24)
              store_step with h_ite_v29 as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_ite_v29 h_v23 v23
              ite_done hinv16 hG with (eo_ite_false_rep _ hx_19 h_v29)
            · ite_branch hbv_19
              ite_stuck hinv11 hG with hx_19)
          store_step with h_ite_v30 as ⟨v30, s12, hinv12, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_ite_v30 h_v18 v18
          ite_done hinv12 hG with (eo_ite_true_rep _ hx_15 h_v30)
        · ite_branch hbv_15
          store_step with Store.literal_boolean_spec s7 false hinv7 h64 as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v14 v14
          ite_done hinv8 hG with (eo_ite_false_rep _ hx_15 h_v31)
        · ite_branch hbv_15
          ite_stuck hinv7 hG with hx_15)
      store_step with h_ite_v32 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_ite_v32 h_v14 hinv7 s7 v14
      have h_ite_v59 := (show if_9_eo__24str_5fre_5fincludes_5fconcat s8 v32 a0 a2 a3 a1 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_9_eo__24str_5fre_5fincludes_5fconcat
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s8
        rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
        · ite_branch hbv_33
          store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v32 v32
          ite_done hinv9 hG with (eo_ite_true_rep _ hx_33 h_v33)
        · ite_branch hbv_33
          store_step with CtorSpec.eo_re_2e_2a.constant s8 hinv8 h64 as ⟨v34, s9, hinv9, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v32 v32
          store_step with CtorSpec.eo_re_2e_2b_2b.constant s9 hinv9 h64 as ⟨v35, s10, hinv10, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 dropping
          store_step with CtorSpec.eo_re_2eallchar.constant s10 hinv10 h64 as ⟨v36, s11, hinv11, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 h_v35 dropping hinv10 s10
          store_step with Store.apply_rep s11 v35 v36 _ _ hinv11 h64 h_v35 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s12, hinv12, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 dropping h_v35 h_v36 hinv11 s11 v35 v36
          store_step with CtorSpec.eo_str_2eto_5fre.constant s12 hinv12 h64 as ⟨v38, s13, hinv13, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 h_v37 dropping hinv12 s12
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s13 _ _ rfl hinv13 h64 as ⟨v39, s14, hinv14, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 h_v37 h_v38 dropping hinv13 s13
          store_step with Store.apply_rep s14 v38 v39 _ _ hinv14 h64 h_v38 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s15, hinv15, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 h_v37 dropping h_v38 h_v39 hinv14 s14 v38 v39
          store_step with Store.apply_rep s15 v37 v40 _ _ hinv15 h64 h_v37 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s16, hinv16, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v34 dropping h_v37 h_v40 hinv15 s15 v37 v40
          store_step with Store.apply_rep s16 v34 v41 _ _ hinv16 h64 h_v34 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s17, hinv17, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v34 h_v41 hinv16 s16 v34 v41
          step as ⟨e_v43, he_v43⟩
          store_step with Store.builtin_spec_eq s17 e_v43 (by rw [he_v43]; rfl) h_a0 h_v42 hinv17 h64 as ⟨v43, s18, hinv18, h_v43⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_a0 h_v42 he_v43 hinv17 e_v43 s17 v42
          have h_ite_v55 := (show if_7_eo__24str_5fre_5fincludes_5fconcat s18 v43 a2 a3 a1 ⦃ r s' => s'.Inv ∧ s18.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_7_eo__24str_5fre_5fincludes_5fconcat
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s18
            rcases Store.boolean_value_term h_v43 with ⟨hx_44, hbv_44⟩ | ⟨hx_44, hbv_44⟩ | ⟨hx_44, hbv_44⟩
            · ite_branch hbv_44
              store_step with CtorSpec.eo_re_2e_2b_2b.constant s18 hinv18 h64 as ⟨v44, s19, hinv19, h_v44⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v43 v43
              store_step with Store.apply_rep s19 v44 a2 _ _ hinv19 h64 h_v44 h_a2 (by ns_tac) (by ns_tac) as ⟨v45, s20, hinv20, h_v45⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v44 v44
              store_step with Store.apply_rep s20 v45 a3 _ _ hinv20 h64 h_v45 h_a3 (by ns_tac) (by ns_tac) as ⟨v46, s21, hinv21, h_v46⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v45 v45
              step as ⟨e_v47, he_v47⟩
              store_step with Store.builtin_spec_eq s21 e_v47 (by rw [he_v47]; rfl) h_a1 h_v46 hinv21 h64 as ⟨v47, s22, hinv22, h_v47⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v46 he_v47 hinv21 e_v47 s21 v46
              have h_ite_v53 := (show if_6_eo__24str_5fre_5fincludes_5fconcat s22 v47 a2 a3 a1 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_6_eo__24str_5fre_5fincludes_5fconcat
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s22
                rcases Store.boolean_value_term h_v47 with ⟨hx_48, hbv_48⟩ | ⟨hx_48, hbv_48⟩ | ⟨hx_48, hbv_48⟩
                · ite_branch hbv_48
                  store_step with Store.literal_boolean_spec s22 true hinv22 h64 as ⟨v48, s23, hinv23, h_v48⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v47 v47
                  ite_done hinv23 hG with (eo_ite_true_rep _ hx_48 h_v48)
                · ite_branch hbv_48
                  store_step with CtorSpec.eo_re_2e_2b_2b.constant s22 hinv22 h64 as ⟨v49, s23, hinv23, h_v49⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v47 v47
                  store_step with Store.apply_rep s23 v49 a2 _ _ hinv23 h64 h_v49 h_a2 (by ns_tac) (by ns_tac) as ⟨v50, s24, hinv24, h_v50⟩ growing hG carrying h_a1 h_a3 dropping h_a2 h_v49 v49
                  store_step with Store.apply_rep s24 v50 a3 _ _ hinv24 h64 h_v50 h_a3 (by ns_tac) (by ns_tac) as ⟨v51, s25, hinv25, h_v51⟩ growing hG carrying h_a1 dropping h_a3 h_v50 hinv24 s24 v50
                  store_step with ih.eo__24str_5fre_5fincludes_5frec s25 a1 v51 _ _ hinv25 h64 (hG.rem hrem) h_a1 h_v51 as ⟨v52, s26, hinv26, h_v52⟩ growing hG carrying dropping h_a1 h_v51 hinv25 s25 v51
                  ite_done hinv26 hG with (eo_ite_false_rep _ hx_48 h_v52)
                · ite_branch hbv_48
                  ite_stuck hinv22 hG with hx_48)
              store_step with h_ite_v53 as ⟨v53, s23, hinv23, h_v53⟩ growing hG carrying dropping h_a1 h_a2 h_a3 h_ite_v53 h_v47 hinv22 s22 v47
              ite_done hinv23 hG with (eo_ite_true_rep _ hx_44 h_v53)
            · ite_branch hbv_44
              store_step with Store.literal_boolean_spec s18 false hinv18 h64 as ⟨v54, s19, hinv19, h_v54⟩ growing hG carrying dropping h_a1 h_a2 h_v43 v43
              ite_done hinv19 hG with (eo_ite_false_rep _ hx_44 h_v54)
            · ite_branch hbv_44
              ite_stuck hinv18 hG with hx_44)
          store_step with h_ite_v55 as ⟨v55, s19, hinv19, h_v55⟩ growing hG carrying dropping h_a1 h_a2 h_ite_v55 h_v43 hinv18 s18 v43
          have h_ite_v58 := (show if_8_eo__24str_5fre_5fincludes_5fconcat s19 v55 ⦃ r s' => s'.Inv ∧ s19.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_8_eo__24str_5fre_5fincludes_5fconcat
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s19
            rcases Store.boolean_value_term h_v55 with ⟨hx_56, hbv_56⟩ | ⟨hx_56, hbv_56⟩ | ⟨hx_56, hbv_56⟩
            · ite_branch hbv_56
              store_step with Store.literal_boolean_spec s19 true hinv19 h64 as ⟨v56, s20, hinv20, h_v56⟩ growing hG carrying dropping h_v55 v55
              ite_done hinv20 hG with (eo_ite_true_rep _ hx_56 h_v56)
            · ite_branch hbv_56
              store_step with Store.literal_boolean_spec s19 false hinv19 h64 as ⟨v57, s20, hinv20, h_v57⟩ growing hG carrying dropping h_v55 v55
              ite_done hinv20 hG with (eo_ite_false_rep _ hx_56 h_v57)
            · ite_branch hbv_56
              ite_stuck hinv19 hG with hx_56)
          store_step with h_ite_v58 as ⟨v58, s20, hinv20, h_v58⟩ growing hG carrying dropping h_ite_v58 h_v55 hinv19 s19 v55
          ite_done hinv20 hG with (eo_ite_false_rep _ hx_33 h_v58)
        · ite_branch hbv_33
          ite_stuck hinv8 hG with hx_33)
      store_step with h_ite_v59 as ⟨v59, s9, hinv9, h_v59⟩ growing hG carrying dropping h_a0 h_a1 h_a2 h_ite_v59 h_v32 hinv8 s8 v32
      ite_done hinv9 hG with (eo_ite_false_rep _ hx_10 h_v59)
    · ite_branch hbv_10
      ite_stuck hinv3 hG with hx_10)
  store_step with h_ite_v60 as ⟨v60, s4, hinv4, h_v60⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v60 h_v9 hinv3 s3 v9
  case_done hinv4 hG with h_v60 in EoCases.__str_re_includes_concat.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__str_re_includes_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fincludes_5fconcat.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __str_re_includes_concat x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_includes_concat.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_includes_concat
  unfold EoCases.__str_re_includes_concat.case_0
  logos_eq

theorem body_eo__24str_5fre_5fincludes_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24str_5fre_5fincludes_5fconcat s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_includes_concat x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fincludes_5fconcat.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24str_5fre_5fincludes_5fconcat
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24str_5fre_5fincludes_5fconcat_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__str_re_includes_concat.case_0

theorem eo__24str_5fre_5fincludes_5fconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fincludes_5fconcat.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24str_5fre_5fincludes_5fconcat
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1115#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24str_5fre_5fincludes_5fconcat s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__str_re_includes_concat x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_1115 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1115 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fincludes_5fconcat_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fincludes_5flhs_5fstar
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_lhs_star.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_star.case_0
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_star.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_star.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v6 h_v8 h_v9 dropping h_v1 h_v2 h_v3 h_v5 hinv1 s1 v1 v2 v3 v5
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_re_includes_lhs_star.case_0
  store_step with CtorSpec.eo_re_2eallchar.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v6 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_re_includes_lhs_star.case_0
  pat_unapply h_v6 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv3 else hinv3 hG in EoCases.__str_re_includes_lhs_star.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v13 h_v14 dropping h_v11 h_v6 h_v9 hinv3 s3 v11 v6 v9
  pat_same v13 v15 with h_v13 h_v15 using hinv4 else hinv4 hG in EoCases.__str_re_includes_lhs_star.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s4 _ _ rfl hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v14 dropping h_v13 h_v15 hinv4 s4 v13 v15
  pat_same v14 v16 with h_v14 h_v16 using hinv5 else hinv5 hG in EoCases.__str_re_includes_lhs_star.case_0
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v14 h_v16 hinv5 s5 v14 v16
  case_done hinv6 hG with h_v17 in EoCases.__str_re_includes_lhs_star.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v5 hn_v6 hn_v8 hn_v9 hn_v13 hn_v14

/-- Case 0 of `$str_re_includes_lhs_star`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fincludes_5flhs_5fstar
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_mult) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_lhs_star.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fincludes_5flhs_5fstar
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_lhs_star.case_1
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_star.case_1
  pat_unapply h_a1 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_star.case_1
  store_step with CtorSpec.eo_re_2e_2a.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a1 h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__str_re_includes_lhs_star.case_1
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s2 e_v8 (by rw [he_v8]; rfl) h_v2 h_v6 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v6 dropping h_v5 h_v7 he_v8 hinv2 e_v8 s2 v5 v7
  have h_ite_v11 := (show if_1_eo__24str_5fre_5fincludes_5flhs_5fstar s3 v8 v2 v6 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5fre_5fincludes_5flhs_5fstar
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v6 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
    · ite_branch hbv_9
      store_step with ih.eo__24str_5fre_5fincludes_5frec s3 v2 v6 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v6 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying dropping h_v2 h_v6 h_v8 v2 v6 v8
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_9 h_v10)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v11 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v2 h_v6 h_v8 hinv3 s3 v2 v6 v8
  case_done hinv4 hG with h_v11 in EoCases.__str_re_includes_lhs_star.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v5 hn_v6

/-- Case 1 of `$str_re_includes_lhs_star`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fre_5fincludes_5flhs_5fstar
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_mult) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_lhs_star.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fre_5fincludes_5flhs_5fstar
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_lhs_star.case_2
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_star.case_2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_eq s1 e_v4 (by rw [he_v4]; rfl) h_v2 h_a1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  have h_ite_v7 := (show if_2_eo__24str_5fre_5fincludes_5flhs_5fstar s2 v4 v2 a1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fre_5fincludes_5flhs_5fstar
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a1 h_v2 dropping h_v4 v4
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with ih.eo__24str_5fre_5fincludes_5frec s2 v2 a1 _ _ hinv2 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying dropping h_a1 h_v2 h_v4 v2 v4
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_5 h_v6)
    · ite_branch hbv_5
      ite_stuck hinv2 hG with hx_5)
  store_step with h_ite_v7 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_a1 h_ite_v7 h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v7 in EoCases.__str_re_includes_lhs_star.case_2 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 2 of `$str_re_includes_lhs_star`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fre_5fincludes_5flhs_5fstar
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_mult) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_lhs_star.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_star.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_star.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5fre_5fincludes_5flhs_5fstar
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_re_includes_lhs_star.case_3 using hn_a0 hn_a1

/-- logos's `__str_re_includes_lhs_star` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fincludes_5flhs_5fstar.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_includes_lhs_star x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_includes_lhs_star.case_0 x_a0 x_a1, EoCases.__str_re_includes_lhs_star.case_1 x_a0 x_a1, EoCases.__str_re_includes_lhs_star.case_2 x_a0 x_a1, EoCases.__str_re_includes_lhs_star.case_3 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_includes_lhs_star
  unfold EoCases.__str_re_includes_lhs_star.case_0 EoCases.__str_re_includes_lhs_star.case_1 EoCases.__str_re_includes_lhs_star.case_2 EoCases.__str_re_includes_lhs_star.case_3
  logos_eq

theorem body_eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fincludes_5flhs_5fstar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_includes_lhs_star x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fincludes_5flhs_5fstar.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fincludes_5flhs_5fstar
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with try_2_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  case_step with case_3_eo__24str_5fre_5fincludes_5flhs_5fstar_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2
  body_stuck hinv4 hG using hn_a0 hn_a1 hc0 hc1 hc2 hc3 in EoCases.__str_re_includes_lhs_star.case_0 EoCases.__str_re_includes_lhs_star.case_1 EoCases.__str_re_includes_lhs_star.case_2 EoCases.__str_re_includes_lhs_star.case_3

theorem eo__24str_5fre_5fincludes_5flhs_5fstar_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fincludes_5flhs_5fstar.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fincludes_5flhs_5fstar
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1116#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fre_5fincludes_5flhs_5fstar s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_includes_lhs_star x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1116 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1116 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fincludes_5flhs_5fstar_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fincludes_5flhs_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fincludes_5flhs_5funion s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_union.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_union.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fincludes_5flhs_5funion
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_lhs_union.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_lhs_union.case_0
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_lhs_union.case_0
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_eq s1 e_v7 (by rw [he_v7]; rfl) h_v5 h_a1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v10 := (show if_0_eo__24str_5fre_5fincludes_5flhs_5funion s2 v7 v5 a1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fre_5fincludes_5flhs_5funion
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v7 v7
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_8 h_v8)
    · ite_branch hbv_8
      store_step with ih.eo__24str_5fre_5fincludes_5frec s2 v5 a1 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_a1 h_v2 dropping h_v5 h_v7 v5 v7
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_8 h_v9)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v10 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a1 h_v2 dropping h_ite_v10 h_v5 h_v7 hinv2 s2 v5 v7
  have h_ite_v13 := (show if_1_eo__24str_5fre_5fincludes_5flhs_5funion s3 v10 v2 a1 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5fre_5fincludes_5flhs_5funion
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a1 h_v2 dropping h_v10 v10
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_11 h_v11)
    · ite_branch hbv_11
      store_step with ih.eo__24str_5fre_5fincludes_5flhs_5funion s3 v2 a1 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a1 h_v10 h_v2 v10 v2
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_11 h_v12)
    · ite_branch hbv_11
      ite_stuck hinv3 hG with hx_11)
  store_step with h_ite_v13 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying dropping h_a1 h_ite_v13 h_v10 h_v2 hinv3 s3 v10 v2
  case_done hinv4 hG with h_v13 in EoCases.__str_re_includes_lhs_union.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_re_includes_lhs_union`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fincludes_5flhs_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fincludes_5flhs_5funion s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_union.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_union.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fincludes_5flhs_5funion
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_lhs_union.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fincludes_5flhs_5funion_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fre_5fincludes_5flhs_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fincludes_5flhs_5funion s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_lhs_union.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_lhs_union.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fincludes_5flhs_5funion
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_re_includes_lhs_union.case_1 using hn_a0 hn_a1

/-- logos's `__str_re_includes_lhs_union` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fincludes_5flhs_5funion.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_includes_lhs_union x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_includes_lhs_union.case_0 x_a0 x_a1, EoCases.__str_re_includes_lhs_union.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_includes_lhs_union
  unfold EoCases.__str_re_includes_lhs_union.case_0 EoCases.__str_re_includes_lhs_union.case_1
  logos_eq

theorem body_eo__24str_5fre_5fincludes_5flhs_5funion_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fincludes_5flhs_5funion s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_includes_lhs_union x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fincludes_5flhs_5funion.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fincludes_5flhs_5funion
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fre_5fincludes_5flhs_5funion_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fre_5fincludes_5flhs_5funion_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_re_includes_lhs_union.case_0 EoCases.__str_re_includes_lhs_union.case_1

theorem eo__24str_5fre_5fincludes_5flhs_5funion_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fincludes_5flhs_5funion.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fincludes_5flhs_5funion
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1117#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fre_5fincludes_5flhs_5funion s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_includes_lhs_union x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1117 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1117 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fincludes_5flhs_5funion_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_0
  pat_unapply h_v2 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_v5 h_v8 h_v9 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_v5 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_0
  pat_unapply h_a1 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_0
  pat_unapply h_v13 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v5 h_v14 h_v16 h_v17 dropping h_a1 h_v11 h_v13 h_v9 hinv3 s3 v11 v13 v9
  pat_same v16 v18 with h_v16 h_v18 using hinv4 else hinv4 hG in EoCases.__str_re_includes_rec.case_0
  pat_unapply h_v14 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv4 else hinv4 hG in EoCases.__str_re_includes_rec.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s4 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v5 h_v17 h_v20 h_v21 dropping h_v14 h_v16 h_v18 hinv4 s4 v14 v16 v18
  pat_same v20 v22 with h_v20 h_v22 using hinv5 else hinv5 hG in EoCases.__str_re_includes_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v5 h_v17 h_v21 dropping h_v20 h_v22 hinv5 s5 v20 v22
  pat_same v21 v23 with h_v21 h_v23 using hinv6 else hinv6 hG in EoCases.__str_re_includes_rec.case_0
  step as ⟨e_v24, he_v24⟩
  store_step with Store.builtin_spec_eq s6 e_v24 (by rw [he_v24]; rfl) h_v5 h_v17 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v5 h_v17 dropping h_v21 h_v23 he_v24 hinv6 e_v24 s6 v21 v23
  have h_ite_v27 := (show if_0_eo__24str_5fre_5fincludes_5frec s7 v24 v5 v17 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fre_5fincludes_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    rcases Store.boolean_value_term h_v24 with ⟨hx_25, hbv_25⟩ | ⟨hx_25, hbv_25⟩ | ⟨hx_25, hbv_25⟩
    · ite_branch hbv_25
      store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_v5 h_v17 dropping h_v24 v24
      ite_done hinv8 hG with (eo_ite_true_rep _ hx_25 h_v25)
    · ite_branch hbv_25
      store_step with ih.eo__24str_5fre_5fincludes_5fbase_5frec s7 v5 v17 _ _ hinv7 h64 (hG.rem hrem) h_v5 h_v17 as ⟨v26, s8, hinv8, h_v26⟩ growing hG carrying dropping h_v17 h_v24 h_v5 v17 v24 v5
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_25 h_v26)
    · ite_branch hbv_25
      ite_stuck hinv7 hG with hx_25)
  store_step with h_ite_v27 as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying dropping h_ite_v27 h_v17 h_v24 h_v5 hinv7 s7 v17 v24 v5
  case_done hinv8 hG with h_v27 in EoCases.__str_re_includes_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v13 hn_v14 hn_v16 hn_v17 hn_v20 hn_v21

/-- Case 0 of `$str_re_includes_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fincludes_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_1
  pat_unapply h_v2 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_1
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_v5 h_v8 h_v9 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_1
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_v5 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_1
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_eq s3 e_v12 (by rw [he_v12]; rfl) h_v5 h_a1 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_v5 dropping h_v11 h_v9 he_v12 hinv3 e_v12 s3 v11 v9
  have h_ite_v15 := (show if_2_eo__24str_5fre_5fincludes_5frec s4 v12 v5 a1 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fre_5fincludes_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_v5 dropping h_v12 v12
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_13 h_v13)
    · ite_branch hbv_13
      store_step with ih.eo__24str_5fre_5fincludes_5fbase_5frec s4 v5 a1 _ _ hinv4 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying dropping h_a1 h_v12 h_v5 v12 v5
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_13 h_v14)
    · ite_branch hbv_13
      ite_stuck hinv4 hG with hx_13)
  store_step with h_ite_v15 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying dropping h_a1 h_ite_v15 h_v12 h_v5 hinv4 s4 v12 v5
  case_done hinv5 hG with h_v15 in EoCases.__str_re_includes_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

/-- Case 1 of `$str_re_includes_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fre_5fincludes_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_2
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_2
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_2
  pat_unapply h_v9 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_2
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v5 h_v12 h_v15 h_v16 dropping h_v11 h_v13 h_v9 hinv2 s2 v11 v13 v9
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_2
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v12 h_v16 dropping h_v15 h_v17 hinv3 s3 v15 v17
  pat_same v16 v18 with h_v16 h_v18 using hinv4 else hinv4 hG in EoCases.__str_re_includes_rec.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v16 h_v18 hinv4 s4 v16 v18
  store_step with Store.apply_rep s5 v19 v5 _ _ hinv5 h64 h_v19 h_v5 (by ns_tac) (by ns_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v19 hinv5 s5 v19
  store_step with Store.apply_rep s6 v20 v2 _ _ hinv6 h64 h_v20 h_v2 (by ns_tac) (by ns_tac) as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v20 hinv6 s6 v20
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_eq s7 e_v22 (by rw [he_v22]; rfl) h_v21 h_v12 hinv7 h64 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v21 he_v22 hinv7 e_v22 s7 v21
  have h_ite_v28 := (show if_3_eo__24str_5fre_5fincludes_5frec s8 v22 v5 v2 v12 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24str_5fre_5fincludes_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s8
    rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
    · ite_branch hbv_23
      store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v22 v22
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_23 h_v23)
    · ite_branch hbv_23
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s8 hinv8 h64 as ⟨v24, s9, hinv9, h_v24⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v22 v22
      store_step with Store.apply_rep s9 v24 v5 _ _ hinv9 h64 h_v24 h_v5 (by ns_tac) (by ns_tac) as ⟨v25, s10, hinv10, h_v25⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v24 v24
      store_step with Store.apply_rep s10 v25 v2 _ _ hinv10 h64 h_v25 h_v2 (by ns_tac) (by ns_tac) as ⟨v26, s11, hinv11, h_v26⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v25 v25
      store_step with ih.eo__24str_5fre_5fincludes_5fbase_5frec s11 v26 v12 _ _ hinv11 h64 (hG.rem hrem) h_v26 h_v12 as ⟨v27, s12, hinv12, h_v27⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v26 v26
      ite_done hinv12 hG with (eo_ite_false_rep _ hx_23 h_v27)
    · ite_branch hbv_23
      ite_stuck hinv8 hG with hx_23)
  store_step with h_ite_v28 as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_ite_v28 h_v22 hinv8 s8 v22
  have h_ite_v34 := (show if_4_eo__24str_5fre_5fincludes_5frec s9 v28 v5 v2 v12 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24str_5fre_5fincludes_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s9
    rcases Store.boolean_value_term h_v28 with ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩
    · ite_branch hbv_29
      store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v28 v28
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_29 h_v29)
    · ite_branch hbv_29
      store_step with CtorSpec.eo_str_2eto_5fre.constant s9 hinv9 h64 as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v28 v28
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s10 _ _ rfl hinv10 h64 as ⟨v31, s11, hinv11, h_v31⟩ growing hG carrying h_v2 h_v5 h_v12 h_v30 dropping
      store_step with Store.apply_rep s11 v30 v31 _ _ hinv11 h64 h_v30 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s12, hinv12, h_v32⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v30 h_v31 hinv11 s11 v30 v31
      store_step with ih.eo__24str_5fre_5fincludes_5fconcat s12 v5 v2 v12 v32 _ _ _ _ hinv12 h64 (hG.rem hrem) h_v5 h_v2 h_v12 h_v32 as ⟨v33, s13, hinv13, h_v33⟩ growing hG carrying dropping h_v12 h_v2 h_v32 h_v5 hinv12 s12 v12 v2 v32 v5
      ite_done hinv13 hG with (eo_ite_false_rep _ hx_29 h_v33)
    · ite_branch hbv_29
      ite_stuck hinv9 hG with hx_29)
  store_step with h_ite_v34 as ⟨v34, s10, hinv10, h_v34⟩ growing hG carrying dropping h_ite_v34 h_v12 h_v2 h_v28 h_v5 hinv9 s9 v12 v2 v28 v5
  case_done hinv10 hG with h_v34 in EoCases.__str_re_includes_rec.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16

/-- Case 2 of `$str_re_includes_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fre_5fincludes_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rec.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_3
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_3
  pat_unapply h_v2 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_3
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_v5 h_v8 h_v9 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_3
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v5 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_3
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_eq s3 e_v12 (by rw [he_v12]; rfl) h_a0 h_v5 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a0 h_v5 dropping h_v11 h_v9 he_v12 hinv3 e_v12 s3 v11 v9
  have h_ite_v15 := (show if_6_eo__24str_5fre_5fincludes_5frec s4 v12 a0 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_6_eo__24str_5fre_5fincludes_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a0 h_v5 dropping h_v12 v12
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_13 h_v13)
    · ite_branch hbv_13
      store_step with ih.eo__24str_5fre_5fincludes_5fbase_5frec s4 a0 v5 _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v5 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying dropping h_a0 h_v12 h_v5 v12 v5
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_13 h_v14)
    · ite_branch hbv_13
      ite_stuck hinv4 hG with hx_13)
  store_step with h_ite_v15 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying dropping h_a0 h_ite_v15 h_v12 h_v5 hinv4 s4 v12 v5
  case_done hinv5 hG with h_v15 in EoCases.__str_re_includes_rec.case_3 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

/-- Case 3 of `$str_re_includes_rec`, called behind the test of its first pattern. -/
theorem try_3_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_3_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24str_5fre_5fincludes_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rec.case_3
  · simp only [ite_true]
    exact case_3_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_4_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_4_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_4
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_4
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_4
  store_step with ih.eo__24str_5fre_5fincludes_5fconcat s2 v5 v2 v12 v9 _ _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v2 h_v12 h_v9 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying dropping h_v11 h_v12 h_v13 h_v2 h_v5 h_v9 hinv2 s2 v11 v12 v13 v2 v5 v9
  case_done hinv3 hG with h_v14 in EoCases.__str_re_includes_rec.case_4 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 4 of `$str_re_includes_rec`, called behind the test of its first pattern. -/
theorem try_4_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_4_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24str_5fre_5fincludes_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rec.case_4
  · simp only [ite_true]
    exact case_4_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_5_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_5_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rec.case_5
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_5
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_re_includes_rec.case_5
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_re_includes_rec.case_5
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_re_includes_rec.case_5
  store_step with CtorSpec.eo_re_2e_2a.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v9 hinv3 s3 v11 v9
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s4 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v12 dropping hinv4 s4
  store_step with CtorSpec.eo_re_2eallchar.constant s5 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v12 h_v13 dropping hinv5 s5
  store_step with Store.apply_rep s6 v13 v14 _ _ hinv6 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v13 h_v14 hinv6 s6 v13 v14
  store_step with CtorSpec.eo_str_2eto_5fre.constant s7 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v12 h_v15 dropping hinv7 s7
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v12 h_v15 h_v16 dropping hinv8 s8
  store_step with Store.apply_rep s9 v16 v17 _ _ hinv9 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v12 h_v15 dropping h_v16 h_v17 hinv9 s9 v16 v17
  store_step with Store.apply_rep s10 v15 v18 _ _ hinv10 h64 h_v15 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v15 h_v18 hinv10 s10 v15 v18
  store_step with Store.apply_rep s11 v12 v19 _ _ hinv11 h64 h_v12 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v19 hinv11 s11 v12 v19
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_eq s12 e_v21 (by rw [he_v21]; rfl) h_v5 h_v20 hinv12 h64 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v2 dropping h_v20 h_v5 he_v21 hinv12 e_v21 s12 v20 v5
  store_step with CtorSpec.eo_str_2eto_5fre.constant s13 hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v2 h_v21 dropping hinv13 s13
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s14 _ _ rfl hinv14 h64 as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v2 h_v21 h_v22 dropping hinv14 s14
  store_step with Store.apply_rep s15 v22 v23 _ _ hinv15 h64 h_v22 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v2 h_v21 dropping h_v22 h_v23 hinv15 s15 v22 v23
  step as ⟨e_v25, he_v25⟩
  store_step with Store.builtin_spec_eq s16 e_v25 (by rw [he_v25]; rfl) h_v2 h_v24 hinv16 h64 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v21 dropping h_v2 h_v24 he_v25 hinv16 e_v25 s16 v2 v24
  step as ⟨e_v26, he_v26⟩
  store_step with Store.builtin_spec_and s17 e_v26 (by rw [he_v26]; rfl) h_v21 h_v25 hinv17 h64 as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying dropping h_v21 h_v25 he_v26 hinv17 e_v26 s17 v21 v25
  case_done hinv18 hG with h_v26 in EoCases.__str_re_includes_rec.case_5 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

/-- Case 5 of `$str_re_includes_rec`, called behind the test of its first pattern. -/
theorem try_5_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_5_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24str_5fre_5fincludes_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rec.case_5
  · simp only [ite_true]
    exact case_5_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_6_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_6_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rec.case_6 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rec.case_6 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_re_includes_rec.case_6 using hn_a0 hn_a1

/-- logos's `__str_re_includes_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fincludes_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_includes_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_includes_rec.case_0 x_a0 x_a1, EoCases.__str_re_includes_rec.case_1 x_a0 x_a1, EoCases.__str_re_includes_rec.case_2 x_a0 x_a1, EoCases.__str_re_includes_rec.case_3 x_a0 x_a1, EoCases.__str_re_includes_rec.case_4 x_a0 x_a1, EoCases.__str_re_includes_rec.case_5 x_a0 x_a1, EoCases.__str_re_includes_rec.case_6 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_includes_rec
  unfold EoCases.__str_re_includes_rec.case_0 EoCases.__str_re_includes_rec.case_1 EoCases.__str_re_includes_rec.case_2 EoCases.__str_re_includes_rec.case_3 EoCases.__str_re_includes_rec.case_4 EoCases.__str_re_includes_rec.case_5 EoCases.__str_re_includes_rec.case_6
  logos_eq

theorem body_eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fincludes_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_includes_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fincludes_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fincludes_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fre_5fincludes_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24str_5fre_5fincludes_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with try_2_eo__24str_5fre_5fincludes_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  case_step with try_3_eo__24str_5fre_5fincludes_5frec_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2
  case_step with try_4_eo__24str_5fre_5fincludes_5frec_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2 hc3
  case_step with try_5_eo__24str_5fre_5fincludes_5frec_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4
  case_step with case_6_eo__24str_5fre_5fincludes_5frec_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4 hc5
  body_stuck hinv7 hG using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4 hc5 hc6 in EoCases.__str_re_includes_rec.case_0 EoCases.__str_re_includes_rec.case_1 EoCases.__str_re_includes_rec.case_2 EoCases.__str_re_includes_rec.case_3 EoCases.__str_re_includes_rec.case_4 EoCases.__str_re_includes_rec.case_5 EoCases.__str_re_includes_rec.case_6

theorem eo__24str_5fre_5fincludes_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fincludes_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fincludes_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1118#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fre_5fincludes_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_includes_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1118 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1118 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fincludes_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fre_5fincludes_5frhs_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fincludes_5frhs_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rhs_inter.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rhs_inter.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fincludes_5frhs_5finter
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_includes_rhs_inter.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_re_includes_rhs_inter.case_0
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_re_includes_rhs_inter.case_0
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_eq s1 e_v7 (by rw [he_v7]; rfl) h_a0 h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v10 := (show if_0_eo__24str_5fre_5fincludes_5frhs_5finter s2 v7 a0 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fre_5fincludes_5frhs_5finter
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v7 v7
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_8 h_v8)
    · ite_branch hbv_8
      store_step with ih.eo__24str_5fre_5fincludes_5frec s2 a0 v5 _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v5 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_a0 h_v2 dropping h_v5 h_v7 v5 v7
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_8 h_v9)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v10 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v10 h_v5 h_v7 hinv2 s2 v5 v7
  have h_ite_v13 := (show if_1_eo__24str_5fre_5fincludes_5frhs_5finter s3 v10 a0 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5fre_5fincludes_5frhs_5finter
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a0 h_v2 dropping h_v10 v10
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_11 h_v11)
    · ite_branch hbv_11
      store_step with ih.eo__24str_5fre_5fincludes_5frhs_5finter s3 a0 v2 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a0 h_v10 h_v2 v10 v2
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_11 h_v12)
    · ite_branch hbv_11
      ite_stuck hinv3 hG with hx_11)
  store_step with h_ite_v13 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying dropping h_a0 h_ite_v13 h_v10 h_v2 hinv3 s3 v10 v2
  case_done hinv4 hG with h_v13 in EoCases.__str_re_includes_rhs_inter.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_re_includes_rhs_inter`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fre_5fincludes_5frhs_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fre_5fincludes_5frhs_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rhs_inter.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rhs_inter.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fre_5fincludes_5frhs_5finter
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_re_includes_rhs_inter.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fre_5fincludes_5frhs_5finter_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fre_5fincludes_5frhs_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fincludes_5frhs_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_includes_rhs_inter.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_includes_rhs_inter.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fincludes_5frhs_5finter
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_re_includes_rhs_inter.case_1 using hn_a0 hn_a1

/-- logos's `__str_re_includes_rhs_inter` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fincludes_5frhs_5finter.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_includes_rhs_inter x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_includes_rhs_inter.case_0 x_a0 x_a1, EoCases.__str_re_includes_rhs_inter.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_includes_rhs_inter
  unfold EoCases.__str_re_includes_rhs_inter.case_0 EoCases.__str_re_includes_rhs_inter.case_1
  logos_eq

theorem body_eo__24str_5fre_5fincludes_5frhs_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fincludes_5frhs_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_includes_rhs_inter x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fincludes_5frhs_5finter.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fincludes_5frhs_5finter
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fre_5fincludes_5frhs_5finter_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fre_5fincludes_5frhs_5finter_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_re_includes_rhs_inter.case_0 EoCases.__str_re_includes_rhs_inter.case_1

theorem eo__24str_5fre_5fincludes_5frhs_5finter_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fincludes_5frhs_5finter.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fincludes_5frhs_5finter
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1119#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fre_5fincludes_5frhs_5finter s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_includes_rhs_inter x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1119 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1119 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fincludes_5frhs_5finter_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
