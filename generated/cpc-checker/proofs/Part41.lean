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

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a2 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a2 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  simp only [ite_true]
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a3 h_v1 h_v2 dropping h_a2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v10 h_v11 dropping h_a3 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v15 h_v18 dropping h_v17 h_v19 hinv3 s3 v17 v19
  pat_same v18 v20 with h_v18 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v15 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v22 h_v23 dropping h_v15 h_v18 h_v20 hinv4 s4 v15 v18 v20
  pat_same v22 v24 with h_v22 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_same v23 a0 with h_v23 h_a0 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 dropping h_v22 h_v23 h_v24 hinv5 s5 v22 v23 v24
  pat_same v8 v25 with h_v8 h_v25 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_v25 h_v8 hinv6 s6 v25 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s7 hinv7 h64 as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a0 h_a1 h_v2 h_v26 dropping hinv7 s7
  store_step with Store.apply_rep s8 v27 a0 _ _ hinv8 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a1 h_v2 h_v26 dropping h_a0 h_v27 hinv8 s8 v27
  store_step with Store.apply_rep s9 v28 a1 _ _ hinv9 h64 h_v28 h_a1 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_a1 h_v2 h_v26 dropping h_v28 hinv9 s9 v28
  store_step with Store.apply_rep s10 v29 a1 _ _ hinv10 h64 h_v29 h_a1 (by ns_tac) (by ns_tac) as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_v2 h_v26 dropping h_a1 h_v29 hinv10 s10 v29
  store_step with Store.apply_rep s11 v26 v30 _ _ hinv11 h64 h_v26 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_v2 dropping h_v26 h_v30 hinv11 s11 v26 v30
  store_step with CtorSpec.eo_Seq.constant s12 hinv12 h64 as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_v2 h_v31 dropping hinv12 s12
  store_step with Store.apply_rep s13 v32 v2 _ _ hinv13 h64 h_v32 h_v2 (by ns_tac) (by ns_tac) as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying h_v31 dropping h_v2 h_v32 hinv13 s13 v2 v32
  store_step with ih.eo__24seq_5fempty s14 v33 _ hinv14 h64 (hG.rem hrem) h_v33 as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying h_v31 dropping h_v33 hinv14 s14 v33
  store_step with Store.apply_mk_rep s15 v31 v34 _ _ hinv15 h64 h_v31 h_v34 as ⟨v35, s16, hinv16, h_v35⟩ growing hG carrying dropping h_v31 h_v34 hinv15 s15 v31 v34
  case_done hinv16 hG with h_v35 in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18 hn_v22 hn_v23

/-- logos's `__eo_prog_str_substr_char_start_eq_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_substr_char_start_eq_len x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_char_start_eq_len
  unfold EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_char_start_eq_len x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_char_start_eq_len x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v56 h_v57 dropping h_v49 h_v50 h_v51 h_v53 hinv10 s10 v49 v50 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v57 a4 with h_v57 h_a4 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v54 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v61 h_v63 h_v64 dropping h_v54 h_v56 h_v57 h_v58 h_v60 hinv11 s11 v54 v56 v57 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v64 a2 with h_v64 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v61 a3 with h_v61 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 dropping h_v61 h_v63 h_v64 h_v65 hinv12 s12 v61 v63 v64 v65
  pat_same v47 v66 with h_v47 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v67, s14, hinv14, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v47 h_v66 hinv13 s13 v47 v66
  pat_same v40 v67 with h_v40 h_v67 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v68, s15, hinv15, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v67 hinv14 s14 v40 v67
  store_step with CtorSpec.eo_str_2esubstr.constant s15 hinv15 h64 as ⟨v69, s16, hinv16, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v70, s17, hinv17, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping hinv16 s16
  store_step with Store.apply_rep s17 v70 a0 _ _ hinv17 h64 h_v70 h_a0 (by ns_tac) (by ns_tac) as ⟨v71, s18, hinv18, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v70 hinv17 s17 v70
  store_step with Store.apply_rep s18 v71 a1 _ _ hinv18 h64 h_v71 h_a1 (by ns_tac) (by ns_tac) as ⟨v72, s19, hinv19, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v71 hinv18 s18 v71
  store_step with Store.apply_rep s19 v72 a2 _ _ hinv19 h64 h_v72 h_a2 (by ns_tac) (by ns_tac) as ⟨v73, s20, hinv20, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v72 hinv19 s19 v72
  store_step with Store.apply_rep s20 v69 v73 _ _ hinv20 h64 h_v69 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s21, hinv21, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping h_v69 h_v73 hinv20 s20 v69 v73
  store_step with Store.apply_rep s21 v74 a3 _ _ hinv21 h64 h_v74 h_a3 (by ns_tac) (by ns_tac) as ⟨v75, s22, hinv22, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping h_v74 hinv21 s21 v74
  store_step with Store.apply_rep s22 v75 a4 _ _ hinv22 h64 h_v75 h_a4 (by ns_tac) (by ns_tac) as ⟨v76, s23, hinv23, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v68 dropping h_a4 h_v75 hinv22 s22 v75
  store_step with Store.apply_rep s23 v68 v76 _ _ hinv23 h64 h_v68 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s24, hinv24, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v68 h_v76 hinv23 s23 v68 v76
  store_step with CtorSpec.eo_str_2esubstr.constant s24 hinv24 h64 as ⟨v78, s25, hinv25, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v77 dropping hinv24 s24
  store_step with Store.apply_rep s25 v78 a0 _ _ hinv25 h64 h_v78 h_a0 (by ns_tac) (by ns_tac) as ⟨v79, s26, hinv26, h_v79⟩ growing hG carrying h_a1 h_a2 h_a3 h_v77 dropping h_a0 h_v78 hinv25 s25 v78
  store_step with CtorSpec.eo__2b.constant s26 hinv26 h64 as ⟨v80, s27, hinv27, h_v80⟩ growing hG carrying h_a1 h_a2 h_a3 h_v77 h_v79 dropping hinv26 s26
  store_step with Store.apply_rep s27 v80 a1 _ _ hinv27 h64 h_v80 h_a1 (by ns_tac) (by ns_tac) as ⟨v81, s28, hinv28, h_v81⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 dropping h_a1 h_v80 hinv27 s27 v80
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v82, s29, hinv29, h_v82⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 dropping hinv28 s28
  store_step with Store.apply_rep s29 v82 a3 _ _ hinv29 h64 h_v82 h_a3 (by ns_tac) (by ns_tac) as ⟨v83, s30, hinv30, h_v83⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 dropping h_v82 hinv29 s29 v82
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v84, s31, hinv31, h_v84⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 h_v83 dropping hinv30 s30
  store_step with Store.apply_rep s31 v83 v84 _ _ hinv31 h64 h_v83 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s32, hinv32, h_v85⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 dropping h_v83 h_v84 hinv31 s31 v83 v84
  store_step with Store.apply_rep s32 v81 v85 _ _ hinv32 h64 h_v81 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s33, hinv33, h_v86⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 dropping h_v81 h_v85 hinv32 s32 v81 v85
  store_step with Store.apply_rep s33 v79 v86 _ _ hinv33 h64 h_v79 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s34, hinv34, h_v87⟩ growing hG carrying h_a2 h_a3 h_v77 dropping h_v79 h_v86 hinv33 s33 v79 v86
  store_step with CtorSpec.eo__2d.constant s34 hinv34 h64 as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_a2 h_a3 h_v77 h_v87 dropping hinv34 s34
  store_step with Store.apply_rep s35 v88 a2 _ _ hinv35 h64 h_v88 h_a2 (by ns_tac) (by ns_tac) as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying h_a3 h_v77 h_v87 dropping h_a2 h_v88 hinv35 s35 v88
  store_step with Store.apply_rep s36 v89 a3 _ _ hinv36 h64 h_v89 h_a3 (by ns_tac) (by ns_tac) as ⟨v90, s37, hinv37, h_v90⟩ growing hG carrying h_v77 h_v87 dropping h_a3 h_v89 hinv36 s36 v89
  store_step with Store.apply_rep s37 v87 v90 _ _ hinv37 h64 h_v87 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s38, hinv38, h_v91⟩ growing hG carrying h_v77 dropping h_v87 h_v90 hinv37 s37 v87 v90
  store_step with Store.apply_rep s38 v77 v91 _ _ hinv38 h64 h_v77 h_v91 (by ns_tac) (by ns_tac) as ⟨v92, s39, hinv39, h_v92⟩ growing hG carrying dropping h_v77 h_v91 hinv38 s38 v77 v91
  case_done hinv39 hG with h_v92 in EoCases.__eo_prog_str_substr_combine1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64

/-- logos's `__eo_prog_str_substr_combine1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine1
  unfold EoCases.__eo_prog_str_substr_combine1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine1.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v56 h_v57 dropping h_v49 h_v50 h_v51 h_v53 hinv10 s10 v49 v50 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v61 h_v63 h_v64 dropping h_v56 h_v57 h_v58 h_v60 hinv11 s11 v56 v57 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v64 a2 with h_v64 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v61 a3 with h_v61 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v54 a4 with h_v54 h_a4 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 dropping h_v54 h_v61 h_v63 h_v64 h_v65 hinv12 s12 v54 v61 v63 v64 v65
  pat_same v47 v66 with h_v47 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v67, s14, hinv14, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v47 h_v66 hinv13 s13 v47 v66
  pat_same v40 v67 with h_v40 h_v67 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v68, s15, hinv15, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v67 hinv14 s14 v40 v67
  store_step with CtorSpec.eo_str_2esubstr.constant s15 hinv15 h64 as ⟨v69, s16, hinv16, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v70, s17, hinv17, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping hinv16 s16
  store_step with Store.apply_rep s17 v70 a0 _ _ hinv17 h64 h_v70 h_a0 (by ns_tac) (by ns_tac) as ⟨v71, s18, hinv18, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v70 hinv17 s17 v70
  store_step with Store.apply_rep s18 v71 a1 _ _ hinv18 h64 h_v71 h_a1 (by ns_tac) (by ns_tac) as ⟨v72, s19, hinv19, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v71 hinv18 s18 v71
  store_step with Store.apply_rep s19 v72 a2 _ _ hinv19 h64 h_v72 h_a2 (by ns_tac) (by ns_tac) as ⟨v73, s20, hinv20, h_v73⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 h_v69 dropping h_a2 h_v72 hinv19 s19 v72
  store_step with Store.apply_rep s20 v69 v73 _ _ hinv20 h64 h_v69 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s21, hinv21, h_v74⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 dropping h_v69 h_v73 hinv20 s20 v69 v73
  store_step with Store.apply_rep s21 v74 a3 _ _ hinv21 h64 h_v74 h_a3 (by ns_tac) (by ns_tac) as ⟨v75, s22, hinv22, h_v75⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 dropping h_v74 hinv21 s21 v74
  store_step with Store.apply_rep s22 v75 a4 _ _ hinv22 h64 h_v75 h_a4 (by ns_tac) (by ns_tac) as ⟨v76, s23, hinv23, h_v76⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 dropping h_v75 hinv22 s22 v75
  store_step with Store.apply_rep s23 v68 v76 _ _ hinv23 h64 h_v68 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s24, hinv24, h_v77⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_v68 h_v76 hinv23 s23 v68 v76
  store_step with CtorSpec.eo_str_2esubstr.constant s24 hinv24 h64 as ⟨v78, s25, hinv25, h_v78⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v77 dropping hinv24 s24
  store_step with Store.apply_rep s25 v78 a0 _ _ hinv25 h64 h_v78 h_a0 (by ns_tac) (by ns_tac) as ⟨v79, s26, hinv26, h_v79⟩ growing hG carrying h_a1 h_a3 h_a4 h_v77 dropping h_a0 h_v78 hinv25 s25 v78
  store_step with CtorSpec.eo__2b.constant s26 hinv26 h64 as ⟨v80, s27, hinv27, h_v80⟩ growing hG carrying h_a1 h_a3 h_a4 h_v77 h_v79 dropping hinv26 s26
  store_step with Store.apply_rep s27 v80 a1 _ _ hinv27 h64 h_v80 h_a1 (by ns_tac) (by ns_tac) as ⟨v81, s28, hinv28, h_v81⟩ growing hG carrying h_a3 h_a4 h_v77 h_v79 dropping h_a1 h_v80 hinv27 s27 v80
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v82, s29, hinv29, h_v82⟩ growing hG carrying h_a3 h_a4 h_v77 h_v79 h_v81 dropping hinv28 s28
  store_step with Store.apply_rep s29 v82 a3 _ _ hinv29 h64 h_v82 h_a3 (by ns_tac) (by ns_tac) as ⟨v83, s30, hinv30, h_v83⟩ growing hG carrying h_a4 h_v77 h_v79 h_v81 dropping h_a3 h_v82 hinv29 s29 v82
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v84, s31, hinv31, h_v84⟩ growing hG carrying h_a4 h_v77 h_v79 h_v81 h_v83 dropping hinv30 s30
  store_step with Store.apply_rep s31 v83 v84 _ _ hinv31 h64 h_v83 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s32, hinv32, h_v85⟩ growing hG carrying h_a4 h_v77 h_v79 h_v81 dropping h_v83 h_v84 hinv31 s31 v83 v84
  store_step with Store.apply_rep s32 v81 v85 _ _ hinv32 h64 h_v81 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s33, hinv33, h_v86⟩ growing hG carrying h_a4 h_v77 h_v79 dropping h_v81 h_v85 hinv32 s32 v81 v85
  store_step with Store.apply_rep s33 v79 v86 _ _ hinv33 h64 h_v79 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s34, hinv34, h_v87⟩ growing hG carrying h_a4 h_v77 dropping h_v79 h_v86 hinv33 s33 v79 v86
  store_step with Store.apply_rep s34 v87 a4 _ _ hinv34 h64 h_v87 h_a4 (by ns_tac) (by ns_tac) as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_v77 dropping h_a4 h_v87 hinv34 s34 v87
  store_step with Store.apply_rep s35 v77 v88 _ _ hinv35 h64 h_v77 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying dropping h_v77 h_v88 hinv35 s35 v77 v88
  case_done hinv36 hG with h_v89 in EoCases.__eo_prog_str_substr_combine2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64

/-- logos's `__eo_prog_str_substr_combine2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine2
  unfold EoCases.__eo_prog_str_substr_combine2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine2.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo_str_2elen.constant s10 hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v53 h_v54 dropping h_v49 h_v50 h_v51 hinv10 s10 v49 v50 v51
  pat_same v53 v55 with h_v53 h_v55 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v54 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v58 h_v61 h_v63 h_v64 dropping h_v53 h_v54 h_v55 h_v57 h_v60 hinv11 s11 v53 v54 v55 v57 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v64 a0 with h_v64 h_a0 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v61 a1 with h_v61 h_a1 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v58 a2 with h_v58 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v47 as ⟨v67, v68, x_v67, x_v68, h_v67, h_v68, hn_v67, hn_v68⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v67 as ⟨v70, v71, x_v70, x_v71, h_v70, h_v71, hn_v70, hn_v71⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__2b.constant s12 hinv12 h64 as ⟨v72, s13, hinv13, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v68 h_v70 h_v71 dropping h_v47 h_v58 h_v61 h_v63 h_v64 h_v65 h_v67 hinv12 s12 v47 v58 v61 v63 v64 v65 v67
  pat_same v70 v72 with h_v70 h_v72 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v71 a3 with h_v71 h_a3 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v68 as ⟨v74, v75, x_v74, x_v75, h_v74, h_v75, hn_v74, hn_v75⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v74 as ⟨v77, v78, x_v77, x_v78, h_v77, h_v78, hn_v77, hn_v78⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__2b.constant s13 hinv13 h64 as ⟨v79, s14, hinv14, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v75 h_v77 h_v78 dropping h_v68 h_v70 h_v71 h_v72 h_v74 hinv13 s13 v68 v70 v71 v72 v74
  pat_same v77 v79 with h_v77 h_v79 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v78 a4 with h_v78 h_a4 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v80, s15, hinv15, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v75 dropping h_v77 h_v78 h_v79 hinv14 s14 v77 v78 v79
  pat_same v75 v80 with h_v75 h_v80 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v81, s16, hinv16, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v75 h_v80 hinv15 s15 v75 v80
  pat_same v40 v81 with h_v40 h_v81 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v82, s17, hinv17, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v81 hinv16 s16 v40 v81
  store_step with CtorSpec.eo_str_2esubstr.constant s17 hinv17 h64 as ⟨v83, s18, hinv18, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2esubstr.constant s18 hinv18 h64 as ⟨v84, s19, hinv19, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping hinv18 s18
  store_step with Store.apply_rep s19 v84 a0 _ _ hinv19 h64 h_v84 h_a0 (by ns_tac) (by ns_tac) as ⟨v85, s20, hinv20, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v84 hinv19 s19 v84
  store_step with Store.apply_rep s20 v85 a1 _ _ hinv20 h64 h_v85 h_a1 (by ns_tac) (by ns_tac) as ⟨v86, s21, hinv21, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v85 hinv20 s20 v85
  store_step with Store.apply_rep s21 v86 a2 _ _ hinv21 h64 h_v86 h_a2 (by ns_tac) (by ns_tac) as ⟨v87, s22, hinv22, h_v87⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 h_v83 dropping h_a2 h_v86 hinv21 s21 v86
  store_step with Store.apply_rep s22 v83 v87 _ _ hinv22 h64 h_v83 h_v87 (by ns_tac) (by ns_tac) as ⟨v88, s23, hinv23, h_v88⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 dropping h_v83 h_v87 hinv22 s22 v83 v87
  store_step with Store.apply_rep s23 v88 a3 _ _ hinv23 h64 h_v88 h_a3 (by ns_tac) (by ns_tac) as ⟨v89, s24, hinv24, h_v89⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 dropping h_v88 hinv23 s23 v88
  store_step with Store.apply_rep s24 v89 a4 _ _ hinv24 h64 h_v89 h_a4 (by ns_tac) (by ns_tac) as ⟨v90, s25, hinv25, h_v90⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 dropping h_v89 hinv24 s24 v89
  store_step with Store.apply_rep s25 v82 v90 _ _ hinv25 h64 h_v82 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s26, hinv26, h_v91⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_v82 h_v90 hinv25 s25 v82 v90
  store_step with CtorSpec.eo_str_2esubstr.constant s26 hinv26 h64 as ⟨v92, s27, hinv27, h_v92⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v91 dropping hinv26 s26
  store_step with Store.apply_rep s27 v92 a0 _ _ hinv27 h64 h_v92 h_a0 (by ns_tac) (by ns_tac) as ⟨v93, s28, hinv28, h_v93⟩ growing hG carrying h_a1 h_a3 h_a4 h_v91 dropping h_a0 h_v92 hinv27 s27 v92
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v94, s29, hinv29, h_v94⟩ growing hG carrying h_a1 h_a3 h_a4 h_v91 h_v93 dropping hinv28 s28
  store_step with Store.apply_rep s29 v94 a1 _ _ hinv29 h64 h_v94 h_a1 (by ns_tac) (by ns_tac) as ⟨v95, s30, hinv30, h_v95⟩ growing hG carrying h_a3 h_a4 h_v91 h_v93 dropping h_a1 h_v94 hinv29 s29 v94
  store_step with CtorSpec.eo__2b.constant s30 hinv30 h64 as ⟨v96, s31, hinv31, h_v96⟩ growing hG carrying h_a3 h_a4 h_v91 h_v93 h_v95 dropping hinv30 s30
  store_step with Store.apply_rep s31 v96 a3 _ _ hinv31 h64 h_v96 h_a3 (by ns_tac) (by ns_tac) as ⟨v97, s32, hinv32, h_v97⟩ growing hG carrying h_a4 h_v91 h_v93 h_v95 dropping h_a3 h_v96 hinv31 s31 v96
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by rfl) hinv32 h64 as ⟨v98, s33, hinv33, h_v98⟩ growing hG carrying h_a4 h_v91 h_v93 h_v95 h_v97 dropping hinv32 s32
  store_step with Store.apply_rep s33 v97 v98 _ _ hinv33 h64 h_v97 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s34, hinv34, h_v99⟩ growing hG carrying h_a4 h_v91 h_v93 h_v95 dropping h_v97 h_v98 hinv33 s33 v97 v98
  store_step with Store.apply_rep s34 v95 v99 _ _ hinv34 h64 h_v95 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s35, hinv35, h_v100⟩ growing hG carrying h_a4 h_v91 h_v93 dropping h_v95 h_v99 hinv34 s34 v95 v99
  store_step with Store.apply_rep s35 v93 v100 _ _ hinv35 h64 h_v93 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s36, hinv36, h_v101⟩ growing hG carrying h_a4 h_v91 dropping h_v100 h_v93 hinv35 s35 v100 v93
  store_step with Store.apply_rep s36 v101 a4 _ _ hinv36 h64 h_v101 h_a4 (by ns_tac) (by ns_tac) as ⟨v102, s37, hinv37, h_v102⟩ growing hG carrying h_v91 dropping h_a4 h_v101 hinv36 s36 v101
  store_step with Store.apply_rep s37 v91 v102 _ _ hinv37 h64 h_v91 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s38, hinv38, h_v103⟩ growing hG carrying dropping h_v102 h_v91 hinv37 s37 v102 v91
  case_done hinv38 hG with h_v103 in EoCases.__eo_prog_str_substr_combine3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v57 hn_v58 hn_v60 hn_v61 hn_v63 hn_v64 hn_v67 hn_v68 hn_v70 hn_v71 hn_v74 hn_v75 hn_v77 hn_v78

/-- logos's `__eo_prog_str_substr_combine3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine3
  unfold EoCases.__eo_prog_str_substr_combine3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine3.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__2b.constant s10 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v56 h_v57 dropping h_v49 h_v50 h_v51 h_v53 hinv10 s10 v49 v50 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v57 a3 with h_v57 h_a3 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v54 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__2b.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v61 h_v63 h_v64 dropping h_v54 h_v56 h_v57 h_v58 h_v60 hinv11 s11 v54 v56 v57 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v64 a4 with h_v64 h_a4 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v61 dropping h_v63 h_v64 h_v65 hinv12 s12 v63 v64 v65
  pat_same v61 v66 with h_v61 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v47 as ⟨v68, v69, x_v68, x_v69, h_v68, h_v69, hn_v68, hn_v69⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo_str_2elen.constant s13 hinv13 h64 as ⟨v70, s14, hinv14, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v68 h_v69 dropping h_v47 h_v61 h_v66 hinv13 s13 v47 v61 v66
  pat_same v68 v70 with h_v68 h_v70 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v69 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v72 as ⟨v75, v76, x_v75, x_v76, h_v75, h_v76, hn_v75, hn_v76⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v75 as ⟨v78, v79, x_v78, x_v79, h_v78, h_v79, hn_v78, hn_v79⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s14 hinv14 h64 as ⟨v80, s15, hinv15, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v73 h_v76 h_v78 h_v79 dropping h_v68 h_v69 h_v70 h_v72 h_v75 hinv14 s14 v68 v69 v70 v72 v75
  pat_same v78 v80 with h_v78 h_v80 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v79 a0 with h_v79 h_a0 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v76 a1 with h_v76 h_a1 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v73 a2 with h_v73 h_a2 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v81, s16, hinv16, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v73 h_v76 h_v78 h_v79 h_v80 hinv15 s15 v73 v76 v78 v79 v80
  pat_same v40 v81 with h_v40 h_v81 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v82, s17, hinv17, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v81 hinv16 s16 v40 v81
  store_step with CtorSpec.eo_str_2esubstr.constant s17 hinv17 h64 as ⟨v83, s18, hinv18, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2esubstr.constant s18 hinv18 h64 as ⟨v84, s19, hinv19, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping hinv18 s18
  store_step with Store.apply_rep s19 v84 a0 _ _ hinv19 h64 h_v84 h_a0 (by ns_tac) (by ns_tac) as ⟨v85, s20, hinv20, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v84 hinv19 s19 v84
  store_step with Store.apply_rep s20 v85 a1 _ _ hinv20 h64 h_v85 h_a1 (by ns_tac) (by ns_tac) as ⟨v86, s21, hinv21, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v85 hinv20 s20 v85
  store_step with Store.apply_rep s21 v86 a2 _ _ hinv21 h64 h_v86 h_a2 (by ns_tac) (by ns_tac) as ⟨v87, s22, hinv22, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v86 hinv21 s21 v86
  store_step with Store.apply_rep s22 v83 v87 _ _ hinv22 h64 h_v83 h_v87 (by ns_tac) (by ns_tac) as ⟨v88, s23, hinv23, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping h_v83 h_v87 hinv22 s22 v83 v87
  store_step with Store.apply_rep s23 v88 a3 _ _ hinv23 h64 h_v88 h_a3 (by ns_tac) (by ns_tac) as ⟨v89, s24, hinv24, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping h_v88 hinv23 s23 v88
  store_step with Store.apply_rep s24 v89 a4 _ _ hinv24 h64 h_v89 h_a4 (by ns_tac) (by ns_tac) as ⟨v90, s25, hinv25, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v82 dropping h_a4 h_v89 hinv24 s24 v89
  store_step with Store.apply_rep s25 v82 v90 _ _ hinv25 h64 h_v82 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s26, hinv26, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v82 h_v90 hinv25 s25 v82 v90
  store_step with CtorSpec.eo_str_2esubstr.constant s26 hinv26 h64 as ⟨v92, s27, hinv27, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v91 dropping hinv26 s26
  store_step with Store.apply_rep s27 v92 a0 _ _ hinv27 h64 h_v92 h_a0 (by ns_tac) (by ns_tac) as ⟨v93, s28, hinv28, h_v93⟩ growing hG carrying h_a1 h_a2 h_a3 h_v91 dropping h_a0 h_v92 hinv27 s27 v92
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v94, s29, hinv29, h_v94⟩ growing hG carrying h_a1 h_a2 h_a3 h_v91 h_v93 dropping hinv28 s28
  store_step with Store.apply_rep s29 v94 a1 _ _ hinv29 h64 h_v94 h_a1 (by ns_tac) (by ns_tac) as ⟨v95, s30, hinv30, h_v95⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 dropping h_a1 h_v94 hinv29 s29 v94
  store_step with CtorSpec.eo__2b.constant s30 hinv30 h64 as ⟨v96, s31, hinv31, h_v96⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 dropping hinv30 s30
  store_step with Store.apply_rep s31 v96 a3 _ _ hinv31 h64 h_v96 h_a3 (by ns_tac) (by ns_tac) as ⟨v97, s32, hinv32, h_v97⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 dropping h_v96 hinv31 s31 v96
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by rfl) hinv32 h64 as ⟨v98, s33, hinv33, h_v98⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 h_v97 dropping hinv32 s32
  store_step with Store.apply_rep s33 v97 v98 _ _ hinv33 h64 h_v97 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s34, hinv34, h_v99⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 dropping h_v97 h_v98 hinv33 s33 v97 v98
  store_step with Store.apply_rep s34 v95 v99 _ _ hinv34 h64 h_v95 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s35, hinv35, h_v100⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 dropping h_v95 h_v99 hinv34 s34 v95 v99
  store_step with Store.apply_rep s35 v93 v100 _ _ hinv35 h64 h_v93 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s36, hinv36, h_v101⟩ growing hG carrying h_a2 h_a3 h_v91 dropping h_v100 h_v93 hinv35 s35 v100 v93
  store_step with CtorSpec.eo__2d.constant s36 hinv36 h64 as ⟨v102, s37, hinv37, h_v102⟩ growing hG carrying h_a2 h_a3 h_v91 h_v101 dropping hinv36 s36
  store_step with Store.apply_rep s37 v102 a2 _ _ hinv37 h64 h_v102 h_a2 (by ns_tac) (by ns_tac) as ⟨v103, s38, hinv38, h_v103⟩ growing hG carrying h_a3 h_v91 h_v101 dropping h_a2 h_v102 hinv37 s37 v102
  store_step with Store.apply_rep s38 v103 a3 _ _ hinv38 h64 h_v103 h_a3 (by ns_tac) (by ns_tac) as ⟨v104, s39, hinv39, h_v104⟩ growing hG carrying h_v91 h_v101 dropping h_a3 h_v103 hinv38 s38 v103
  store_step with Store.apply_rep s39 v101 v104 _ _ hinv39 h64 h_v101 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s40, hinv40, h_v105⟩ growing hG carrying h_v91 dropping h_v101 h_v104 hinv39 s39 v101 v104
  store_step with Store.apply_rep s40 v91 v105 _ _ hinv40 h64 h_v91 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s41, hinv41, h_v106⟩ growing hG carrying dropping h_v105 h_v91 hinv40 s40 v105 v91
  case_done hinv41 hG with h_v106 in EoCases.__eo_prog_str_substr_combine4.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64 hn_v68 hn_v69 hn_v72 hn_v73 hn_v75 hn_v76 hn_v78 hn_v79

/-- logos's `__eo_prog_str_substr_combine4` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine4
  unfold EoCases.__eo_prog_str_substr_combine4.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine4.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v24 h_v25 dropping h_a5 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v29 h_v35 h_v36 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v36 a0 with h_v36 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v29 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__2b.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v40 h_v42 h_v43 dropping h_v29 h_v35 h_v36 h_v37 h_v39 hinv7 s7 v29 v35 v36 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v43 a2 with h_v43 h_a2 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v40 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__2b.constant s8 hinv8 h64 as ⟨v51, s9, hinv9, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v47 h_v49 h_v50 dropping h_v40 h_v42 h_v43 h_v44 h_v46 hinv8 s8 v40 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v50 a3 with h_v50 h_a3 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by rfl) hinv9 h64 as ⟨v52, s10, hinv10, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v47 dropping h_v49 h_v50 h_v51 hinv9 s9 v49 v50 v51
  pat_same v47 v52 with h_v47 h_v52 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v53, s11, hinv11, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 dropping h_v47 h_v52 hinv10 s10 v47 v52
  pat_same v22 v53 with h_v22 h_v53 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v54, s12, hinv12, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v22 h_v53 hinv11 s11 v22 v53
  store_step with CtorSpec.eo_str_2esubstr.constant s12 hinv12 h64 as ⟨v55, s13, hinv13, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v54 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v56, s14, hinv14, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v54 h_v55 dropping hinv13 s13
  store_step with Store.apply_rep s14 v56 a0 _ _ hinv14 h64 h_v56 h_a0 (by ns_tac) (by ns_tac) as ⟨v57, s15, hinv15, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v54 h_v55 dropping h_v56 hinv14 s14 v56
  store_step with Store.apply_rep s15 v57 a1 _ _ hinv15 h64 h_v57 h_a1 (by ns_tac) (by ns_tac) as ⟨v58, s16, hinv16, h_v58⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 h_v55 dropping h_a1 h_v57 hinv15 s15 v57
  store_step with Store.apply_rep s16 v55 v58 _ _ hinv16 h64 h_v55 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s17, hinv17, h_v59⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 dropping h_v55 h_v58 hinv16 s16 v55 v58
  store_step with Store.apply_rep s17 v59 a2 _ _ hinv17 h64 h_v59 h_a2 (by ns_tac) (by ns_tac) as ⟨v60, s18, hinv18, h_v60⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 dropping h_v59 hinv17 s17 v59
  store_step with Store.apply_rep s18 v60 a3 _ _ hinv18 h64 h_v60 h_a3 (by ns_tac) (by ns_tac) as ⟨v61, s19, hinv19, h_v61⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 dropping h_v60 hinv18 s18 v60
  store_step with Store.apply_rep s19 v54 v61 _ _ hinv19 h64 h_v54 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s20, hinv20, h_v62⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_v54 h_v61 hinv19 s19 v54 v61
  store_step with CtorSpec.eo_str_2esubstr.constant s20 hinv20 h64 as ⟨v63, s21, hinv21, h_v63⟩ growing hG carrying h_a0 h_a2 h_a3 h_v62 dropping hinv20 s20
  store_step with Store.apply_rep s21 v63 a0 _ _ hinv21 h64 h_v63 h_a0 (by ns_tac) (by ns_tac) as ⟨v64, s22, hinv22, h_v64⟩ growing hG carrying h_a2 h_a3 h_v62 dropping h_a0 h_v63 hinv21 s21 v63
  store_step with Store.apply_rep s22 v64 a2 _ _ hinv22 h64 h_v64 h_a2 (by ns_tac) (by ns_tac) as ⟨v65, s23, hinv23, h_v65⟩ growing hG carrying h_a3 h_v62 dropping h_a2 h_v64 hinv22 s22 v64
  store_step with Store.apply_rep s23 v65 a3 _ _ hinv23 h64 h_v65 h_a3 (by ns_tac) (by ns_tac) as ⟨v66, s24, hinv24, h_v66⟩ growing hG carrying h_v62 dropping h_a3 h_v65 hinv23 s23 v65
  store_step with Store.apply_rep s24 v62 v66 _ _ hinv24 h64 h_v62 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s25, hinv25, h_v67⟩ growing hG carrying dropping h_v62 h_v66 hinv24 s24 v62 v66
  case_done hinv25 hG with h_v67 in EoCases.__eo_prog_str_substr_concat1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50

/-- logos's `__eo_prog_str_substr_concat1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_substr_concat1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_concat1
  unfold EoCases.__eo_prog_str_substr_concat1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_concat1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_concat1.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_concat1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping hinv5 s5
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping h_v23 hinv7 s7 v23
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v24 dropping hinv8 s8
  store_step with Store.apply_rep s9 v25 a1 _ _ hinv9 h64 h_v25 h_a1 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v24 dropping h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v26 a2 _ _ hinv10 h64 h_v26 h_a2 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v24 dropping h_v26 hinv10 s10 v26
  store_step with Store.apply_rep s11 v24 v27 _ _ hinv11 h64 h_v24 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping h_v24 h_v27 hinv11 s11 v24 v27
  store_step with Store.apply_rep s12 v22 v28 _ _ hinv12 h64 h_v22 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v22 h_v28 hinv12 s12 v22 v28
  store_step with Store.apply_rep s13 v29 a3 _ _ hinv13 h64 h_v29 h_a3 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v29 hinv13 s13 v29
  store_step with Store.apply_rep s14 v30 a4 _ _ hinv14 h64 h_v30 h_a4 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v30 hinv14 s14 v30
  store_step with Store.apply_rep s15 v21 v31 _ _ hinv15 h64 h_v21 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v21 h_v31 hinv15 s15 v21 v31
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 dropping hinv18 s18
  store_step with Store.apply_rep s19 v35 a1 _ _ hinv19 h64 h_v35 h_a1 (by ns_tac) (by ns_tac) as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 dropping h_a1 h_v35 hinv19 s19 v35
  store_step with Store.apply_rep s20 v36 a2 _ _ hinv20 h64 h_v36 h_a2 (by ns_tac) (by ns_tac) as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 h_v33 h_v34 dropping h_a2 h_v36 hinv20 s20 v36
  step as ⟨e_v38, he_v38⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s21 e_v38 (by rw [he_v38]; rfl) h_v34 h_v37 hinv21 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 h_v33 dropping h_v34 h_v37 he_v38 hinv21 e_v38 s21 v34 v37
  store_step with Store.apply_mk_rep s22 v33 v38 _ _ hinv22 h64 h_v33 h_v38 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 dropping h_v33 h_v38 hinv22 s22 v33 v38
  store_step with CtorSpec.eo__2d.constant s23 hinv23 h64 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 h_v39 dropping hinv23 s23
  store_step with Store.apply_rep s24 v40 a3 _ _ hinv24 h64 h_v40 h_a3 (by ns_tac) (by ns_tac) as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying h_a0 h_a4 h_v32 h_v39 dropping h_a3 h_v40 hinv24 s24 v40
  store_step with CtorSpec.eo_str_2elen.constant s25 hinv25 h64 as ⟨v42, s26, hinv26, h_v42⟩ growing hG carrying h_a0 h_a4 h_v32 h_v39 h_v41 dropping hinv25 s25
  store_step with Store.apply_rep s26 v42 a0 _ _ hinv26 h64 h_v42 h_a0 (by ns_tac) (by ns_tac) as ⟨v43, s27, hinv27, h_v43⟩ growing hG carrying h_a4 h_v32 h_v39 h_v41 dropping h_a0 h_v42 hinv26 s26 v42
  store_step with Store.apply_rep s27 v41 v43 _ _ hinv27 h64 h_v41 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s28, hinv28, h_v44⟩ growing hG carrying h_a4 h_v32 h_v39 dropping h_v41 h_v43 hinv27 s27 v41 v43
  store_step with Store.apply_mk_rep s28 v39 v44 _ _ hinv28 h64 h_v39 h_v44 as ⟨v45, s29, hinv29, h_v45⟩ growing hG carrying h_a4 h_v32 dropping h_v39 h_v44 hinv28 s28 v39 v44
  store_step with Store.apply_mk_rep s29 v45 a4 _ _ hinv29 h64 h_v45 h_a4 as ⟨v46, s30, hinv30, h_v46⟩ growing hG carrying h_v32 dropping h_a4 h_v45 hinv29 s29 v45
  store_step with Store.apply_mk_rep s30 v32 v46 _ _ hinv30 h64 h_v32 h_v46 as ⟨v47, s31, hinv31, h_v47⟩ growing hG carrying dropping h_v32 h_v46 hinv30 s30 v32 v46
  case_done hinv31 hG with h_v47 in EoCases.__eo_prog_str_substr_concat2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_concat2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_substr_concat2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_concat2
  unfold EoCases.__eo_prog_str_substr_concat2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_concat2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_concat2.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_concat2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_ctn.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_ctn.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_str_2esubstr.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_a2 h_v0 h_v2 dropping h_a0 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a2 h_v0 h_v2 dropping h_a1 h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v0 h_v2 dropping h_a2 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v8 v9 _ _ hinv10 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v8 h_v9 hinv10 s10 v8 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_str_substr_ctn.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_substr_ctn` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_substr_ctn x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_ctn.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_ctn
  unfold EoCases.__eo_prog_str_substr_ctn.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_ctn x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dctn.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_ctn.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dctn.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dctn
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_ctn x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_same v14 a0 with h_v14 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v4 v16 with h_v4 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v16 h_v4 hinv3 s3 v16 v4
  store_step with CtorSpec.eo_str_2econtains.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a1 h_a2 h_a3 h_v17 h_v18 dropping h_a0 h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a2 _ _ hinv7 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a1 h_a3 h_v17 h_v18 dropping h_a2 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a3 _ _ hinv8 h64 h_v21 h_a3 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a1 h_v17 h_v18 dropping h_a3 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a1 h_v17 dropping h_v18 h_v22 hinv9 s9 v18 v22
  store_step with Store.apply_rep s10 v23 a1 _ _ hinv10 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_v17 dropping h_a1 h_v23 hinv10 s10 v23
  store_step with Store.apply_rep s11 v17 v24 _ _ hinv11 h64 h_v17 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying dropping h_v17 h_v24 hinv11 s11 v17 v24
  store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_v25 dropping hinv12 s12
  store_step with Store.apply_rep s13 v25 v26 _ _ hinv13 h64 h_v25 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying dropping h_v25 h_v26 hinv13 s13 v25 v26
  case_done hinv14 hG with h_v27 in EoCases.__eo_prog_str_substr_ctn_contra.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- logos's `__eo_prog_str_substr_ctn_contra` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_ctn_contra x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_ctn_contra
  unfold EoCases.__eo_prog_str_substr_ctn_contra.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_ctn_contra x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_ctn_contra.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_ctn_contra x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  simp only [ite_true]
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v10 h_v11 dropping h_a4 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v18 dropping h_v17 h_v19 hinv3 s3 v17 v19
  pat_same v18 v20 with h_v18 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 dropping h_v15 h_v18 h_v20 hinv4 s4 v15 v18 v20
  pat_same v8 v21 with h_v8 h_v21 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v21 h_v8 hinv5 s5 v21 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a1 h_a2 h_v2 h_v22 dropping h_a0 h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a1 _ _ hinv8 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a2 h_v2 h_v22 dropping h_a1 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v25 a2 _ _ hinv9 h64 h_v25 h_a2 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_v2 h_v22 dropping h_a2 h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v22 v26 _ _ hinv10 h64 h_v22 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_v2 dropping h_v22 h_v26 hinv10 s10 v22 v26
  store_step with CtorSpec.eo_Seq.constant s11 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_v2 h_v27 dropping hinv11 s11
  store_step with Store.apply_rep s12 v28 v2 _ _ hinv12 h64 h_v28 h_v2 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_v27 dropping h_v2 h_v28 hinv12 s12 v2 v28
  store_step with ih.eo__24seq_5fempty s13 v29 _ hinv13 h64 (hG.rem hrem) h_v29 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_v27 dropping h_v29 hinv13 s13 v29
  store_step with Store.apply_mk_rep s14 v27 v30 _ _ hinv14 h64 h_v27 h_v30 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying dropping h_v27 h_v30 hinv14 s14 v27 v30
  case_done hinv15 hG with h_v31 in EoCases.__eo_prog_str_substr_empty_range.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_empty_range` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_empty_range x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_empty_range
  unfold EoCases.__eo_prog_str_substr_empty_range.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_empty_range x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_empty_range.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_empty_range x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  simp only [ite_true]
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v10 h_v11 dropping h_a4 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_same v18 a1 with h_v18 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v15 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v21 h_v22 dropping h_v15 h_v17 h_v18 h_v19 hinv3 s3 v15 v17 v18 v19
  pat_same v21 v23 with h_v21 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_same v22 a0 with h_v22 h_a0 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 dropping h_v21 h_v22 h_v23 hinv4 s4 v21 v22 v23
  pat_same v8 v24 with h_v8 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v24 h_v8 hinv5 s5 v24 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v25 dropping hinv6 s6
  store_step with Store.apply_rep s7 v26 a0 _ _ hinv7 h64 h_v26 h_a0 (by ns_tac) (by ns_tac) as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a1 h_a2 h_v2 h_v25 dropping h_a0 h_v26 hinv7 s7 v26
  store_step with Store.apply_rep s8 v27 a1 _ _ hinv8 h64 h_v27 h_a1 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a2 h_v2 h_v25 dropping h_a1 h_v27 hinv8 s8 v27
  store_step with Store.apply_rep s9 v28 a2 _ _ hinv9 h64 h_v28 h_a2 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_v2 h_v25 dropping h_a2 h_v28 hinv9 s9 v28
  store_step with Store.apply_rep s10 v25 v29 _ _ hinv10 h64 h_v25 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_v2 dropping h_v25 h_v29 hinv10 s10 v25 v29
  store_step with CtorSpec.eo_Seq.constant s11 hinv11 h64 as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_v2 h_v30 dropping hinv11 s11
  store_step with Store.apply_rep s12 v31 v2 _ _ hinv12 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_v30 dropping h_v2 h_v31 hinv12 s12 v2 v31
  store_step with ih.eo__24seq_5fempty s13 v32 _ hinv13 h64 (hG.rem hrem) h_v32 as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying h_v30 dropping h_v32 hinv13 s13 v32
  store_step with Store.apply_mk_rep s14 v30 v33 _ _ hinv14 h64 h_v30 h_v33 as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying dropping h_v30 h_v33 hinv14 s14 v30 v33
  case_done hinv15 hG with h_v34 in EoCases.__eo_prog_str_substr_empty_start.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18 hn_v21 hn_v22

/-- logos's `__eo_prog_str_substr_empty_start` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_empty_start x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_empty_start
  unfold EoCases.__eo_prog_str_substr_empty_start.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_empty_start x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_empty_start.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_empty_start x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_start_neg.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_start_neg.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  simp only [ite_true]
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v10 h_v11 dropping h_a4 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  store_step with CtorSpec.eo__3c.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  pat_same v18 a1 with h_v18 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v15 v20 with h_v15 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 dropping h_v15 h_v20 hinv4 s4 v15 v20
  pat_same v8 v21 with h_v8 h_v21 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v21 h_v8 hinv5 s5 v21 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a1 h_a2 h_v2 h_v22 dropping h_a0 h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a1 _ _ hinv8 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a2 h_v2 h_v22 dropping h_a1 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v25 a2 _ _ hinv9 h64 h_v25 h_a2 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_v2 h_v22 dropping h_a2 h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v22 v26 _ _ hinv10 h64 h_v22 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_v2 dropping h_v22 h_v26 hinv10 s10 v22 v26
  store_step with CtorSpec.eo_Seq.constant s11 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_v2 h_v27 dropping hinv11 s11
  store_step with Store.apply_rep s12 v28 v2 _ _ hinv12 h64 h_v28 h_v2 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_v27 dropping h_v2 h_v28 hinv12 s12 v2 v28
  store_step with ih.eo__24seq_5fempty s13 v29 _ hinv13 h64 (hG.rem hrem) h_v29 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_v27 dropping h_v29 hinv13 s13 v29
  store_step with Store.apply_mk_rep s14 v27 v30 _ _ hinv14 h64 h_v27 h_v30 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying dropping h_v27 h_v30 hinv14 s14 v27 v30
  case_done hinv15 hG with h_v31 in EoCases.__eo_prog_str_substr_empty_start_neg.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_empty_start_neg` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_empty_start_neg x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_empty_start_neg.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_empty_start_neg
  unfold EoCases.__eo_prog_str_substr_empty_start_neg.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_empty_start_neg x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_empty_start_neg.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_empty_start_neg x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_str.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_str.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_str.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v13 h_v4 hinv3 s3 v13 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 dropping hinv4 s4
  store_step with Store.apply_rep s5 v15 a0 _ _ hinv5 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v14 dropping h_v15 hinv5 s5 v15
  store_step with Store.apply_rep s6 v16 a1 _ _ hinv6 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a2 h_v14 dropping h_a1 h_v16 hinv6 s6 v16
  store_step with Store.apply_rep s7 v17 a2 _ _ hinv7 h64 h_v17 h_a2 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_v14 dropping h_a2 h_v17 hinv7 s7 v17
  store_step with Store.apply_rep s8 v14 v18 _ _ hinv8 h64 h_v14 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 dropping h_v14 h_v18 hinv8 s8 v14 v18
  store_step with Store.apply_rep s9 v19 a0 _ _ hinv9 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying dropping h_a0 h_v19 hinv9 s9 v19
  case_done hinv10 hG with h_v20 in EoCases.__eo_prog_str_substr_empty_str.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- logos's `__eo_prog_str_substr_empty_str` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_substr_empty_str x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_empty_str.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_empty_str
  unfold EoCases.__eo_prog_str_substr_empty_str.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_empty_str x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_empty_str.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_empty_str x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_eq_empty.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_eq_empty.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v4 v9 with h_v4 h_v9 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v11, x_v11, h_v11⟩ else hinv2 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v11 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v13 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v18, s3, hinv3, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v14 h_v16 h_v17 dropping h_a5 h_v11 h_v13 h_v4 h_v9 hinv2 s2 v11 v13 v4 v9
  pat_same v16 v18 with h_v16 h_v18 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with CtorSpec.eo__3e.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v14 h_v21 h_v23 h_v24 dropping h_v16 h_v17 h_v18 h_v20 hinv3 s3 v16 v17 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_same v24 a3 with h_v24 h_a3 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_same v21 a2 with h_v21 h_a2 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v14 dropping h_v21 h_v23 h_v24 h_v25 hinv4 s4 v21 v23 v24 v25
  pat_same v14 v26 with h_v14 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v28, x_v28, h_v28⟩ else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v28 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v30 as ⟨v33, v34, x_v33, x_v34, h_v33, h_v34, hn_v33, hn_v34⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v33 h_v34 dropping h_a6 h_v14 h_v26 h_v28 h_v30 hinv5 s5 v14 v26 v28 v30
  pat_same v33 v35 with h_v33 h_v35 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_unapply h_v34 as ⟨v37, v38, x_v37, x_v38, h_v37, h_v38, hn_v37, hn_v38⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v39, s7, hinv7, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v37 h_v38 dropping h_v33 h_v34 h_v35 hinv6 s6 v33 v34 v35
  pat_same v37 v39 with h_v37 h_v39 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  pat_same v38 a1 with h_v38 h_a1 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v40, s8, hinv8, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping h_v37 h_v38 h_v39 hinv7 s7 v37 v38 v39
  pat_same v31 v40 with h_v31 h_v40 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_eq_empty.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v41, s9, hinv9, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v31 h_v40 hinv8 s8 v31 v40
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v42, s10, hinv10, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v41 dropping hinv9 s9
  store_step with CtorSpec.eo_str_2esubstr.constant s10 hinv10 h64 as ⟨v43, s11, hinv11, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v41 h_v42 dropping hinv10 s10
  store_step with Store.apply_rep s11 v43 a0 _ _ hinv11 h64 h_v43 h_a0 (by ns_tac) (by ns_tac) as ⟨v44, s12, hinv12, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v41 h_v42 dropping h_v43 hinv11 s11 v43
  store_step with Store.apply_rep s12 v44 a2 _ _ hinv12 h64 h_v44 h_a2 (by ns_tac) (by ns_tac) as ⟨v45, s13, hinv13, h_v45⟩ growing hG carrying h_a0 h_a1 h_a3 h_v41 h_v42 dropping h_a2 h_v44 hinv12 s12 v44
  store_step with Store.apply_rep s13 v45 a3 _ _ hinv13 h64 h_v45 h_a3 (by ns_tac) (by ns_tac) as ⟨v46, s14, hinv14, h_v46⟩ growing hG carrying h_a0 h_a1 h_v41 h_v42 dropping h_a3 h_v45 hinv13 s13 v45
  store_step with Store.apply_rep s14 v42 v46 _ _ hinv14 h64 h_v42 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s15, hinv15, h_v47⟩ growing hG carrying h_a0 h_a1 h_v41 dropping h_v42 h_v46 hinv14 s14 v42 v46
  store_step with Store.apply_rep s15 v47 a1 _ _ hinv15 h64 h_v47 h_a1 (by ns_tac) (by ns_tac) as ⟨v48, s16, hinv16, h_v48⟩ growing hG carrying h_a0 h_a1 h_v41 dropping h_v47 hinv15 s15 v47
  store_step with Store.apply_rep s16 v41 v48 _ _ hinv16 h64 h_v41 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s17, hinv17, h_v49⟩ growing hG carrying h_a0 h_a1 dropping h_v41 h_v48 hinv16 s16 v41 v48
  store_step with CtorSpec.eo__3d.constant s17 hinv17 h64 as ⟨v50, s18, hinv18, h_v50⟩ growing hG carrying h_a0 h_a1 h_v49 dropping hinv17 s17
  store_step with Store.apply_rep s18 v50 a0 _ _ hinv18 h64 h_v50 h_a0 (by ns_tac) (by ns_tac) as ⟨v51, s19, hinv19, h_v51⟩ growing hG carrying h_a1 h_v49 dropping h_a0 h_v50 hinv18 s18 v50
  store_step with Store.apply_rep s19 v51 a1 _ _ hinv19 h64 h_v51 h_a1 (by ns_tac) (by ns_tac) as ⟨v52, s20, hinv20, h_v52⟩ growing hG carrying h_v49 dropping h_a1 h_v51 hinv19 s19 v51
  store_step with Store.apply_rep s20 v49 v52 _ _ hinv20 h64 h_v49 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s21, hinv21, h_v53⟩ growing hG carrying dropping h_v49 h_v52 hinv20 s20 v49 v52
  case_done hinv21 hG with h_v53 in EoCases.__eo_prog_str_substr_eq_empty.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v13 hn_v14 hn_v16 hn_v17 hn_v20 hn_v21 hn_v23 hn_v24 hn_v30 hn_v31 hn_v33 hn_v34 hn_v37 hn_v38

/-- logos's `__eo_prog_str_substr_eq_empty` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_substr_eq_empty x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_eq_empty.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_eq_empty
  unfold EoCases.__eo_prog_str_substr_eq_empty.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_eq_empty x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_eq_empty.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_eq_empty x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_a6 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v22 h_v24 h_v25 dropping h_a5 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo__3e.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a6 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v40 h_v42 h_v43 dropping h_a6 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s9 hinv9 h64 as ⟨v48, s10, hinv10, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v40 h_v46 h_v47 dropping h_v42 h_v43 h_v44 hinv9 s9 v42 v43 v44
  pat_same v46 v48 with h_v46 h_v48 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  pat_same v47 a1 with h_v47 h_a1 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v49, s11, hinv11, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v40 dropping h_v46 h_v47 h_v48 hinv10 s10 v46 v47 v48
  pat_same v40 v49 with h_v40 h_v49 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v50, s12, hinv12, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v40 h_v49 hinv11 s11 v40 v49
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v51, s13, hinv13, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v50 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2esubstr.constant s13 hinv13 h64 as ⟨v52, s14, hinv14, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v50 h_v51 dropping hinv13 s13
  store_step with Store.apply_rep s14 v52 a0 _ _ hinv14 h64 h_v52 h_a0 (by ns_tac) (by ns_tac) as ⟨v53, s15, hinv15, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v50 h_v51 dropping h_v52 hinv14 s14 v52
  store_step with Store.apply_rep s15 v53 a2 _ _ hinv15 h64 h_v53 h_a2 (by ns_tac) (by ns_tac) as ⟨v54, s16, hinv16, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v50 h_v51 dropping h_v53 hinv15 s15 v53
  store_step with Store.apply_rep s16 v54 a3 _ _ hinv16 h64 h_v54 h_a3 (by ns_tac) (by ns_tac) as ⟨v55, s17, hinv17, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_v50 h_v51 dropping h_a3 h_v54 hinv16 s16 v54
  store_step with Store.apply_rep s17 v51 v55 _ _ hinv17 h64 h_v51 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s18, hinv18, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_v50 dropping h_v51 h_v55 hinv17 s17 v51 v55
  store_step with Store.apply_rep s18 v56 a1 _ _ hinv18 h64 h_v56 h_a1 (by ns_tac) (by ns_tac) as ⟨v57, s19, hinv19, h_v57⟩ growing hG carrying h_a0 h_a2 h_v50 dropping h_a1 h_v56 hinv18 s18 v56
  store_step with Store.apply_rep s19 v50 v57 _ _ hinv19 h64 h_v50 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s20, hinv20, h_v58⟩ growing hG carrying h_a0 h_a2 dropping h_v50 h_v57 hinv19 s19 v50 v57
  store_step with CtorSpec.eo__3c_3d.constant s20 hinv20 h64 as ⟨v59, s21, hinv21, h_v59⟩ growing hG carrying h_a0 h_a2 h_v58 dropping hinv20 s20
  store_step with CtorSpec.eo_str_2elen.constant s21 hinv21 h64 as ⟨v60, s22, hinv22, h_v60⟩ growing hG carrying h_a0 h_a2 h_v58 h_v59 dropping hinv21 s21
  store_step with Store.apply_rep s22 v60 a0 _ _ hinv22 h64 h_v60 h_a0 (by ns_tac) (by ns_tac) as ⟨v61, s23, hinv23, h_v61⟩ growing hG carrying h_a2 h_v58 h_v59 dropping h_a0 h_v60 hinv22 s22 v60
  store_step with Store.apply_rep s23 v59 v61 _ _ hinv23 h64 h_v59 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s24, hinv24, h_v62⟩ growing hG carrying h_a2 h_v58 dropping h_v59 h_v61 hinv23 s23 v59 v61
  store_step with Store.apply_rep s24 v62 a2 _ _ hinv24 h64 h_v62 h_a2 (by ns_tac) (by ns_tac) as ⟨v63, s25, hinv25, h_v63⟩ growing hG carrying h_v58 dropping h_a2 h_v62 hinv24 s24 v62
  store_step with Store.apply_rep s25 v58 v63 _ _ hinv25 h64 h_v58 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s26, hinv26, h_v64⟩ growing hG carrying dropping h_v58 h_v63 hinv25 s25 v58 v63
  case_done hinv26 hG with h_v64 in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47

/-- logos's `__eo_prog_str_substr_eq_empty_leq_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_substr_eq_empty_leq_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_eq_empty_leq_len
  unfold EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_eq_empty_leq_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_eq_empty_leq_len.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_eq_empty_leq_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_full.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_full.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_full.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_full.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_full.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_full.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_full.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_full.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_v21 dropping h_v22 hinv6 s6 v22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_v21 h_v23 dropping hinv7 s7
  store_step with Store.apply_rep s8 v23 v24 _ _ hinv8 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_v21 dropping h_v23 h_v24 hinv8 s8 v23 v24
  store_step with Store.apply_rep s9 v25 a1 _ _ hinv9 h64 h_v25 h_a1 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_v21 dropping h_a1 h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v21 v26 _ _ hinv10 h64 h_v21 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 dropping h_v21 h_v26 hinv10 s10 v21 v26
  store_step with Store.apply_rep s11 v27 a0 _ _ hinv11 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying dropping h_a0 h_v27 hinv11 s11 v27
  case_done hinv12 hG with h_v28 in EoCases.__eo_prog_str_substr_full.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_full` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dfull.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_substr_full x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_full.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_full
  unfold EoCases.__eo_prog_str_substr_full.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_full x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dfull.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_substr_full.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dfull_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dfull.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dfull
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_full x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_full_eq.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_full_eq.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  pat_same v4 a1 with h_v4 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_full_eq.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_v13 dropping hinv3 s3
  store_step with Store.apply_rep s4 v14 a0 _ _ hinv4 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_v13 dropping h_v14 hinv4 s4 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_v13 h_v15 dropping hinv5 s5
  store_step with Store.apply_rep s6 v15 v16 _ _ hinv6 h64 h_v15 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_v13 dropping h_v15 h_v16 hinv6 s6 v15 v16
  store_step with Store.apply_rep s7 v17 a1 _ _ hinv7 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_v13 dropping h_a1 h_v17 hinv7 s7 v17
  store_step with Store.apply_rep s8 v13 v18 _ _ hinv8 h64 h_v13 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 dropping h_v13 h_v18 hinv8 s8 v13 v18
  store_step with Store.apply_rep s9 v19 a0 _ _ hinv9 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying dropping h_a0 h_v19 hinv9 s9 v19
  case_done hinv10 hG with h_v20 in EoCases.__eo_prog_str_substr_full_eq.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- logos's `__eo_prog_str_substr_full_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_substr_full_eq x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_full_eq.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_full_eq
  unfold EoCases.__eo_prog_str_substr_full_eq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_full_eq x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_substr_full_eq.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_full_eq x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dfull_2deq_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_len_include.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_len_include.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v11 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with CtorSpec.eo__2b.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v22 h_v24 h_v25 dropping h_v11 h_v17 h_v18 h_v19 h_v21 hinv3 s3 v11 v17 v18 v19 v21
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_same v25 a2 with h_v25 h_a2 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v22 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with CtorSpec.eo__2b.constant s4 hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v29 h_v31 h_v32 dropping h_v22 h_v24 h_v25 h_v26 h_v28 hinv4 s4 v22 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v34, s6, hinv6, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v29 dropping h_v31 h_v32 h_v33 hinv5 s5 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v35, s7, hinv7, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 dropping h_v29 h_v34 hinv6 s6 v29 v34
  pat_same v4 v35 with h_v4 h_v35 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_len_include.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v36, s8, hinv8, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v35 h_v4 hinv7 s7 v35 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s8 hinv8 h64 as ⟨v37, s9, hinv9, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v36 dropping hinv8 s8
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v38, s10, hinv10, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v36 h_v37 dropping hinv9 s9
  store_step with Store.apply_rep s10 v38 a0 _ _ hinv10 h64 h_v38 h_a0 (by ns_tac) (by ns_tac) as ⟨v39, s11, hinv11, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v36 h_v37 dropping h_v38 hinv10 s10 v38
  store_step with Store.apply_rep s11 v39 a1 _ _ hinv11 h64 h_v39 h_a1 (by ns_tac) (by ns_tac) as ⟨v40, s12, hinv12, h_v40⟩ growing hG carrying h_a0 h_a2 h_a3 h_v36 h_v37 dropping h_a1 h_v39 hinv11 s11 v39
  store_step with Store.apply_rep s12 v37 v40 _ _ hinv12 h64 h_v37 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s13, hinv13, h_v41⟩ growing hG carrying h_a0 h_a2 h_a3 h_v36 dropping h_v37 h_v40 hinv12 s12 v37 v40
  store_step with Store.apply_rep s13 v41 a2 _ _ hinv13 h64 h_v41 h_a2 (by ns_tac) (by ns_tac) as ⟨v42, s14, hinv14, h_v42⟩ growing hG carrying h_a0 h_a2 h_a3 h_v36 dropping h_v41 hinv13 s13 v41
  store_step with Store.apply_rep s14 v42 a3 _ _ hinv14 h64 h_v42 h_a3 (by ns_tac) (by ns_tac) as ⟨v43, s15, hinv15, h_v43⟩ growing hG carrying h_a0 h_a2 h_a3 h_v36 dropping h_v42 hinv14 s14 v42
  store_step with Store.apply_rep s15 v36 v43 _ _ hinv15 h64 h_v36 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s16, hinv16, h_v44⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_v36 h_v43 hinv15 s15 v36 v43
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v45, s17, hinv17, h_v45⟩ growing hG carrying h_a0 h_a2 h_a3 h_v44 dropping hinv16 s16
  store_step with Store.apply_rep s17 v45 a0 _ _ hinv17 h64 h_v45 h_a0 (by ns_tac) (by ns_tac) as ⟨v46, s18, hinv18, h_v46⟩ growing hG carrying h_a2 h_a3 h_v44 dropping h_a0 h_v45 hinv17 s17 v45
  store_step with Store.apply_rep s18 v46 a2 _ _ hinv18 h64 h_v46 h_a2 (by ns_tac) (by ns_tac) as ⟨v47, s19, hinv19, h_v47⟩ growing hG carrying h_a3 h_v44 dropping h_a2 h_v46 hinv18 s18 v46
  store_step with Store.apply_rep s19 v47 a3 _ _ hinv19 h64 h_v47 h_a3 (by ns_tac) (by ns_tac) as ⟨v48, s20, hinv20, h_v48⟩ growing hG carrying h_v44 dropping h_a3 h_v47 hinv19 s19 v47
  store_step with Store.apply_rep s20 v44 v48 _ _ hinv20 h64 h_v44 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s21, hinv21, h_v49⟩ growing hG carrying dropping h_v44 h_v48 hinv20 s20 v44 v48
  case_done hinv21 hG with h_v49 in EoCases.__eo_prog_str_substr_len_include.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32

/-- logos's `__eo_prog_str_substr_len_include` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_len_include x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_len_include.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_len_include
  unfold EoCases.__eo_prog_str_substr_len_include.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_len_include x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_len_include.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_len_include x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_len_include_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_len_include_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_len_include_pre.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping hinv5 s5
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 dropping h_v23 hinv7 s7 v23
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 h_v24 dropping hinv8 s8
  store_step with Store.apply_rep s9 v25 a1 _ _ hinv9 h64 h_v25 h_a1 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 h_v24 dropping h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v26 a2 _ _ hinv10 h64 h_v26 h_a2 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 h_v24 dropping h_v26 hinv10 s10 v26
  store_step with Store.apply_rep s11 v24 v27 _ _ hinv11 h64 h_v24 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 dropping h_v24 h_v27 hinv11 s11 v24 v27
  store_step with Store.apply_rep s12 v22 v28 _ _ hinv12 h64 h_v22 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping h_v22 h_v28 hinv12 s12 v22 v28
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v29 dropping hinv13 s13
  store_step with Store.apply_rep s14 v29 v30 _ _ hinv14 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping h_v29 h_v30 hinv14 s14 v29 v30
  store_step with Store.apply_rep s15 v31 a3 _ _ hinv15 h64 h_v31 h_a3 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping h_v31 hinv15 s15 v31
  store_step with Store.apply_rep s16 v21 v32 _ _ hinv16 h64 h_v21 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v21 h_v32 hinv16 s16 v21 v32
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v33 dropping hinv17 s17
  store_step with Store.apply_rep s18 v34 a0 _ _ hinv18 h64 h_v34 h_a0 (by ns_tac) (by ns_tac) as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v33 dropping h_v34 hinv18 s18 v34
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s19 hinv19 h64 as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v33 h_v35 dropping hinv19 s19
  store_step with CtorSpec.eo_str_2esubstr.constant s20 hinv20 h64 as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v33 h_v35 h_v36 dropping hinv20 s20
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v33 h_v35 h_v36 h_v37 dropping hinv21 s21
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v33 h_v35 h_v36 h_v37 h_v38 dropping hinv22 s22
  store_step with Store.apply_rep s23 v39 a1 _ _ hinv23 h64 h_v39 h_a1 (by ns_tac) (by ns_tac) as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_a0 h_a2 h_a3 h_v33 h_v35 h_v36 h_v37 h_v38 dropping h_a1 h_v39 hinv23 s23 v39
  store_step with Store.apply_rep s24 v40 a2 _ _ hinv24 h64 h_v40 h_a2 (by ns_tac) (by ns_tac) as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying h_a0 h_a3 h_v33 h_v35 h_v36 h_v37 h_v38 dropping h_a2 h_v40 hinv24 s24 v40
  step as ⟨e_v42, he_v42⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s25 e_v42 (by rw [he_v42]; rfl) h_v38 h_v41 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v42, s26, hinv26, h_v42⟩ growing hG carrying h_a0 h_a3 h_v33 h_v35 h_v36 h_v37 dropping h_v38 h_v41 he_v42 hinv25 e_v42 s25 v38 v41
  store_step with Store.apply_mk_rep s26 v37 v42 _ _ hinv26 h64 h_v37 h_v42 as ⟨v43, s27, hinv27, h_v43⟩ growing hG carrying h_a0 h_a3 h_v33 h_v35 h_v36 dropping h_v37 h_v42 hinv26 s26 v37 v42
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v44, s28, hinv28, h_v44⟩ growing hG carrying h_a0 h_a3 h_v33 h_v35 h_v36 h_v43 dropping hinv27 s27
  store_step with Store.apply_mk_rep s28 v43 v44 _ _ hinv28 h64 h_v43 h_v44 as ⟨v45, s29, hinv29, h_v45⟩ growing hG carrying h_a0 h_a3 h_v33 h_v35 h_v36 dropping h_v43 h_v44 hinv28 s28 v43 v44
  store_step with CtorSpec.eo__2d.constant s29 hinv29 h64 as ⟨v46, s30, hinv30, h_v46⟩ growing hG carrying h_a0 h_a3 h_v33 h_v35 h_v36 h_v45 dropping hinv29 s29
  store_step with Store.apply_rep s30 v46 a3 _ _ hinv30 h64 h_v46 h_a3 (by ns_tac) (by ns_tac) as ⟨v47, s31, hinv31, h_v47⟩ growing hG carrying h_a0 h_v33 h_v35 h_v36 h_v45 dropping h_a3 h_v46 hinv30 s30 v46
  store_step with CtorSpec.eo_str_2elen.constant s31 hinv31 h64 as ⟨v48, s32, hinv32, h_v48⟩ growing hG carrying h_a0 h_v33 h_v35 h_v36 h_v45 h_v47 dropping hinv31 s31
  store_step with Store.apply_rep s32 v48 a0 _ _ hinv32 h64 h_v48 h_a0 (by ns_tac) (by ns_tac) as ⟨v49, s33, hinv33, h_v49⟩ growing hG carrying h_a0 h_v33 h_v35 h_v36 h_v45 h_v47 dropping h_v48 hinv32 s32 v48
  store_step with Store.apply_rep s33 v47 v49 _ _ hinv33 h64 h_v47 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s34, hinv34, h_v50⟩ growing hG carrying h_a0 h_v33 h_v35 h_v36 h_v45 dropping h_v47 h_v49 hinv33 s33 v47 v49
  store_step with Store.apply_mk_rep s34 v45 v50 _ _ hinv34 h64 h_v45 h_v50 as ⟨v51, s35, hinv35, h_v51⟩ growing hG carrying h_a0 h_v33 h_v35 h_v36 dropping h_v45 h_v50 hinv34 s34 v45 v50
  store_step with Store.apply_mk_rep s35 v36 v51 _ _ hinv35 h64 h_v36 h_v51 as ⟨v52, s36, hinv36, h_v52⟩ growing hG carrying h_a0 h_v33 h_v35 dropping h_v36 h_v51 hinv35 s35 v36 v51
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s36 hinv36 h64 as ⟨v53, s37, hinv37, h_v53⟩ growing hG carrying h_a0 h_v33 h_v35 h_v52 dropping hinv36 s36
  store_step with ih.eo__24eo_5ftypeof s37 a0 _ hinv37 h64 (hG.rem hrem) h_a0 as ⟨v54, s38, hinv38, h_v54⟩ growing hG carrying h_v33 h_v35 h_v52 h_v53 dropping h_a0 hinv37 s37
  store_step with ih.eo__24eo_5fnil s38 v53 v54 _ _ hinv38 h64 (hG.rem hrem) h_v53 h_v54 as ⟨v55, s39, hinv39, h_v55⟩ growing hG carrying h_v33 h_v35 h_v52 dropping h_v53 h_v54 hinv38 s38 v53 v54
  store_step with Store.apply_mk_rep s39 v52 v55 _ _ hinv39 h64 h_v52 h_v55 as ⟨v56, s40, hinv40, h_v56⟩ growing hG carrying h_v33 h_v35 dropping h_v52 h_v55 hinv39 s39 v52 v55
  store_step with Store.apply_mk_rep s40 v35 v56 _ _ hinv40 h64 h_v35 h_v56 as ⟨v57, s41, hinv41, h_v57⟩ growing hG carrying h_v33 dropping h_v35 h_v56 hinv40 s40 v35 v56
  store_step with Store.apply_mk_rep s41 v33 v57 _ _ hinv41 h64 h_v33 h_v57 as ⟨v58, s42, hinv42, h_v58⟩ growing hG carrying dropping h_v33 h_v57 hinv41 s41 v33 v57
  case_done hinv42 hG with h_v58 in EoCases.__eo_prog_str_substr_len_include_pre.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_len_include_pre` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_len_include_pre x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_len_include_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_len_include_pre
  unfold EoCases.__eo_prog_str_substr_len_include_pre.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_len_include_pre x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_len_include_pre.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_len_include_pre x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_len_norm.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_len_norm.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_len_norm.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v22 hinv6 s6 v22
  store_step with Store.apply_rep s7 v23 a1 _ _ hinv7 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a2 _ _ hinv8 h64 h_v24 h_a2 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_v21 dropping h_a2 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v21 v25 _ _ hinv9 h64 h_v21 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 dropping h_v21 h_v25 hinv9 s9 v21 v25
  store_step with CtorSpec.eo_str_2esubstr.constant s10 hinv10 h64 as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_v26 dropping hinv10 s10
  store_step with Store.apply_rep s11 v27 a0 _ _ hinv11 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_v26 dropping h_v27 hinv11 s11 v27
  store_step with Store.apply_rep s12 v28 a1 _ _ hinv12 h64 h_v28 h_a1 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_v26 dropping h_a1 h_v28 hinv12 s12 v28
  store_step with CtorSpec.eo_str_2elen.constant s13 hinv13 h64 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_v26 h_v29 dropping hinv13 s13
  store_step with Store.apply_rep s14 v30 a0 _ _ hinv14 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_v26 h_v29 dropping h_a0 h_v30 hinv14 s14 v30
  store_step with Store.apply_rep s15 v29 v31 _ _ hinv15 h64 h_v29 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_v26 dropping h_v29 h_v31 hinv15 s15 v29 v31
  store_step with Store.apply_rep s16 v26 v32 _ _ hinv16 h64 h_v26 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying dropping h_v26 h_v32 hinv16 s16 v26 v32
  case_done hinv17 hG with h_v33 in EoCases.__eo_prog_str_substr_len_norm.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_len_norm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_substr_len_norm x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_len_norm.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_len_norm
  unfold EoCases.__eo_prog_str_substr_len_norm.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_len_norm x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_len_norm.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_len_norm x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_replace.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_replace.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_replace.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_replace.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v4 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_replace.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v14 h_v15 dropping h_v10 h_v11 h_v12 h_v4 hinv2 s2 v10 v11 v12 v4
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v18, x_v18, h_v18⟩ else hinv3 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v18 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_replace.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v23 h_v24 dropping h_a5 h_v14 h_v15 h_v16 h_v18 h_v20 hinv3 s3 v14 v15 v16 v18 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_replace.case_0
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v27 h_v28 dropping h_v23 h_v24 h_v25 hinv4 s4 v23 v24 v25
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_replace.case_0
  pat_same v28 a1 with h_v28 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_replace.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping h_v27 h_v28 h_v29 hinv5 s5 v27 v28 v29
  pat_same v21 v30 with h_v21 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_replace.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v21 h_v30 hinv6 s6 v21 v30
  store_step with CtorSpec.eo_str_2esubstr.constant s7 hinv7 h64 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2ereplace.constant s8 hinv8 h64 as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping hinv8 s8
  store_step with Store.apply_rep s9 v33 a0 _ _ hinv9 h64 h_v33 h_a0 (by ns_tac) (by ns_tac) as ⟨v34, s10, hinv10, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v33 hinv9 s9 v33
  store_step with Store.apply_rep s10 v34 a1 _ _ hinv10 h64 h_v34 h_a1 (by ns_tac) (by ns_tac) as ⟨v35, s11, hinv11, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v34 hinv10 s10 v34
  store_step with Store.apply_rep s11 v35 a2 _ _ hinv11 h64 h_v35 h_a2 (by ns_tac) (by ns_tac) as ⟨v36, s12, hinv12, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v32 dropping h_v35 hinv11 s11 v35
  store_step with Store.apply_rep s12 v32 v36 _ _ hinv12 h64 h_v32 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s13, hinv13, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping h_v32 h_v36 hinv12 s12 v32 v36
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v38, s14, hinv14, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 h_v37 dropping hinv13 s13
  store_step with Store.apply_rep s14 v37 v38 _ _ hinv14 h64 h_v37 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s15, hinv15, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping h_v37 h_v38 hinv14 s14 v37 v38
  store_step with Store.apply_rep s15 v39 a3 _ _ hinv15 h64 h_v39 h_a3 (by ns_tac) (by ns_tac) as ⟨v40, s16, hinv16, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v31 dropping h_v39 hinv15 s15 v39
  store_step with Store.apply_rep s16 v31 v40 _ _ hinv16 h64 h_v31 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s17, hinv17, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v31 h_v40 hinv16 s16 v31 v40
  store_step with CtorSpec.eo_str_2ereplace.constant s17 hinv17 h64 as ⟨v42, s18, hinv18, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v41 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2esubstr.constant s18 hinv18 h64 as ⟨v43, s19, hinv19, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v41 h_v42 dropping hinv18 s18
  store_step with Store.apply_rep s19 v43 a0 _ _ hinv19 h64 h_v43 h_a0 (by ns_tac) (by ns_tac) as ⟨v44, s20, hinv20, h_v44⟩ growing hG carrying h_a1 h_a2 h_a3 h_v41 h_v42 dropping h_a0 h_v43 hinv19 s19 v43
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s20 0#u32 (0) (by rfl) hinv20 h64 as ⟨v45, s21, hinv21, h_v45⟩ growing hG carrying h_a1 h_a2 h_a3 h_v41 h_v42 h_v44 dropping hinv20 s20
  store_step with Store.apply_rep s21 v44 v45 _ _ hinv21 h64 h_v44 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s22, hinv22, h_v46⟩ growing hG carrying h_a1 h_a2 h_a3 h_v41 h_v42 dropping h_v44 h_v45 hinv21 s21 v44 v45
  store_step with Store.apply_rep s22 v46 a3 _ _ hinv22 h64 h_v46 h_a3 (by ns_tac) (by ns_tac) as ⟨v47, s23, hinv23, h_v47⟩ growing hG carrying h_a1 h_a2 h_v41 h_v42 dropping h_a3 h_v46 hinv22 s22 v46
  store_step with Store.apply_rep s23 v42 v47 _ _ hinv23 h64 h_v42 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s24, hinv24, h_v48⟩ growing hG carrying h_a1 h_a2 h_v41 dropping h_v42 h_v47 hinv23 s23 v42 v47
  store_step with Store.apply_rep s24 v48 a1 _ _ hinv24 h64 h_v48 h_a1 (by ns_tac) (by ns_tac) as ⟨v49, s25, hinv25, h_v49⟩ growing hG carrying h_a2 h_v41 dropping h_a1 h_v48 hinv24 s24 v48
  store_step with Store.apply_rep s25 v49 a2 _ _ hinv25 h64 h_v49 h_a2 (by ns_tac) (by ns_tac) as ⟨v50, s26, hinv26, h_v50⟩ growing hG carrying h_v41 dropping h_a2 h_v49 hinv25 s25 v49
  store_step with Store.apply_rep s26 v41 v50 _ _ hinv26 h64 h_v41 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s27, hinv27, h_v51⟩ growing hG carrying dropping h_v41 h_v50 hinv26 s26 v41 v50
  case_done hinv27 hG with h_v51 in EoCases.__eo_prog_str_substr_replace.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v14 hn_v15 hn_v20 hn_v21 hn_v23 hn_v24 hn_v27 hn_v28

/-- logos's `__eo_prog_str_substr_replace` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dreplace.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_substr_replace x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_replace.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_replace
  unfold EoCases.__eo_prog_str_substr_replace.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_replace x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dreplace.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_replace.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dreplace_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dreplace.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dreplace
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_replace x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dreplace_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a5 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a5 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a5.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  simp only [ite_true]
  pat_unapply h_a5 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v1 h_v2 dropping h_a5
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v2 h_v8 h_v10 h_v11 dropping h_a6 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_same v18 a3 with h_v18 h_a3 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v2 h_v8 dropping h_v15 h_v17 h_v18 h_v19 hinv3 s3 v15 v17 v18 v19
  pat_same v8 v20 with h_v8 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v2 dropping h_v20 h_v8 hinv4 s4 v20 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v2 h_v21 dropping hinv5 s5
  store_step with CtorSpec.eo_str_2esubstr.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v2 h_v21 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v21 h_v22 dropping h_a0 h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a1 _ _ hinv8 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a2 h_a3 h_a4 h_v2 h_v21 h_v22 dropping h_a1 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v25 a2 _ _ hinv9 h64 h_v25 h_a2 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a3 h_a4 h_v2 h_v21 h_v22 dropping h_a2 h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v22 v26 _ _ hinv10 h64 h_v22 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a3 h_a4 h_v2 h_v21 dropping h_v22 h_v26 hinv10 s10 v22 v26
  store_step with Store.apply_rep s11 v27 a3 _ _ hinv11 h64 h_v27 h_a3 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a4 h_v2 h_v21 dropping h_a3 h_v27 hinv11 s11 v27
  store_step with Store.apply_rep s12 v28 a4 _ _ hinv12 h64 h_v28 h_a4 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_v2 h_v21 dropping h_a4 h_v28 hinv12 s12 v28
  store_step with Store.apply_rep s13 v21 v29 _ _ hinv13 h64 h_v21 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_v2 dropping h_v21 h_v29 hinv13 s13 v21 v29
  store_step with CtorSpec.eo_Seq.constant s14 hinv14 h64 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_v2 h_v30 dropping hinv14 s14
  store_step with Store.apply_rep s15 v31 v2 _ _ hinv15 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_v30 dropping h_v2 h_v31 hinv15 s15 v2 v31
  store_step with ih.eo__24seq_5fempty s16 v32 _ hinv16 h64 (hG.rem hrem) h_v32 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_v30 dropping h_v32 hinv16 s16 v32
  store_step with Store.apply_mk_rep s17 v30 v33 _ _ hinv17 h64 h_v30 h_v33 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying dropping h_v30 h_v33 hinv17 s17 v30 v33
  case_done hinv18 hG with h_v34 in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18

/-- logos's `__eo_prog_str_substr_substr_start_geq_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_str_substr_substr_start_geq_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_substr_start_geq_len
  unfold EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_substr_start_geq_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hc0 in EoCases.__eo_prog_str_substr_substr_start_geq_len.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_substr_start_geq_len x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 dropping h_v11 h_v20 hinv4 s4 v11 v20
  pat_same v4 v21 with h_v4 h_v21 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v23, x_v23, h_v23⟩ else hinv5 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v23 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v26 h_v28 h_v29 dropping h_a4 h_v21 h_v23 h_v25 h_v4 hinv5 s5 v21 v23 v25 v4
  pat_same v28 v30 with h_v28 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_unapply h_v29 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_v26 h_v32 h_v33 dropping h_v28 h_v29 h_v30 hinv6 s6 v28 v29 v30
  pat_same v32 v34 with h_v32 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  pat_same v33 a1 with h_v33 h_a1 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_v26 dropping h_v32 h_v33 h_v34 hinv7 s7 v32 v33 v34
  pat_same v26 v35 with h_v26 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v26 h_v35 hinv8 s8 v26 v35
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v36 dropping hinv9 s9
  store_step with CtorSpec.eo_str_2esubstr.constant s10 hinv10 h64 as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_v36 h_v37 dropping hinv10 s10
  store_step with Store.apply_rep s11 v38 a0 _ _ hinv11 h64 h_v38 h_a0 (by ns_tac) (by ns_tac) as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a1 h_a2 h_v36 h_v37 dropping h_a0 h_v38 hinv11 s11 v38
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a1 h_a2 h_v36 h_v37 h_v39 dropping hinv12 s12
  store_step with Store.apply_rep s13 v39 v40 _ _ hinv13 h64 h_v39 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a1 h_a2 h_v36 h_v37 dropping h_v39 h_v40 hinv13 s13 v39 v40
  store_step with Store.apply_rep s14 v41 a2 _ _ hinv14 h64 h_v41 h_a2 (by ns_tac) (by ns_tac) as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a1 h_a2 h_v36 h_v37 dropping h_v41 hinv14 s14 v41
  store_step with Store.apply_rep s15 v37 v42 _ _ hinv15 h64 h_v37 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a1 h_a2 h_v36 dropping h_v37 h_v42 hinv15 s15 v37 v42
  store_step with Store.apply_rep s16 v43 a1 _ _ hinv16 h64 h_v43 h_a1 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_a2 h_v36 dropping h_a1 h_v43 hinv16 s16 v43
  store_step with Store.apply_rep s17 v36 v44 _ _ hinv17 h64 h_v36 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_a2 dropping h_v36 h_v44 hinv17 s17 v36 v44
  store_step with CtorSpec.eo__3c_3d.constant s18 hinv18 h64 as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying h_a2 h_v45 dropping hinv18 s18
  store_step with Store.apply_rep s19 v46 a2 _ _ hinv19 h64 h_v46 h_a2 (by ns_tac) (by ns_tac) as ⟨v47, s20, hinv20, h_v47⟩ growing hG carrying h_v45 dropping h_a2 h_v46 hinv19 s19 v46
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s20 0#u32 (0) (by rfl) hinv20 h64 as ⟨v48, s21, hinv21, h_v48⟩ growing hG carrying h_v45 h_v47 dropping hinv20 s20
  store_step with Store.apply_rep s21 v47 v48 _ _ hinv21 h64 h_v47 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v45 dropping h_v47 h_v48 hinv21 s21 v47 v48
  store_step with Store.apply_rep s22 v45 v49 _ _ hinv22 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying dropping h_v45 h_v49 hinv22 s22 v45 v49
  case_done hinv23 hG with h_v50 in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v25 hn_v26 hn_v28 hn_v29 hn_v32 hn_v33

/-- logos's `__eo_prog_str_substr_z_eq_empty_leq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_z_eq_empty_leq x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_z_eq_empty_leq
  unfold EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_z_eq_empty_leq x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_z_eq_empty_leq.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_z_eq_empty_leq x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_suffixof_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_suffixof_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2delim
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2esuffixof.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo_str_2esubstr.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping h_v7 hinv8 s8 v7
  store_step with CtorSpec.eo__2d.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v8 dropping hinv9 s9
  store_step with CtorSpec.eo_str_2elen.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v4 h_v6 h_v8 h_v9 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v9 v11 _ _ hinv12 h64 h_v9 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_v4 h_v6 h_v8 dropping h_v11 h_v9 hinv12 s12 v11 v9
  store_step with CtorSpec.eo_str_2elen.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_v4 h_v6 h_v8 h_v12 dropping hinv13 s13
  store_step with Store.apply_rep s14 v13 a0 _ _ hinv14 h64 h_v13 h_a0 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_v4 h_v6 h_v8 h_v12 dropping h_v13 hinv14 s14 v13
  store_step with Store.apply_rep s15 v12 v14 _ _ hinv15 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_v4 h_v6 h_v8 dropping h_v12 h_v14 hinv15 s15 v12 v14
  store_step with Store.apply_rep s16 v8 v15 _ _ hinv16 h64 h_v8 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_v4 h_v6 dropping h_v15 h_v8 hinv16 s16 v15 v8
  store_step with CtorSpec.eo_str_2elen.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_v4 h_v6 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a0 _ _ hinv18 h64 h_v17 h_a0 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v4 h_v6 h_v16 dropping h_a0 h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v16 v18 _ _ hinv19 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v4 h_v6 dropping h_v16 h_v18 hinv19 s19 v16 v18
  store_step with Store.apply_rep s20 v6 v19 _ _ hinv20 h64 h_v6 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v4 dropping h_v19 h_v6 hinv20 s20 v19 v6
  store_step with Store.apply_rep s21 v4 v20 _ _ hinv21 h64 h_v4 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying dropping h_v20 h_v4 hinv21 s21 v20 v4
  case_done hinv22 hG with h_v21 in EoCases.__eo_prog_str_suffixof_elim.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_suffixof_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsuffixof_2delim.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_suffixof_elim x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_suffixof_elim.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_suffixof_elim
  unfold EoCases.__eo_prog_str_suffixof_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsuffixof_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dsuffixof_2delim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_suffixof_elim x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsuffixof_2delim.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dsuffixof_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2delim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_suffixof_elim.case_0

theorem eo__24eo_5fprog_5fstr_2dsuffixof_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsuffixof_2delim.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dsuffixof_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsuffixof_2delim s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_suffixof_elim x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsuffixof_2delim_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2deq s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_suffixof_eq.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_suffixof_eq.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2deq
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_unapply h_v11 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_v4 h_v21 h_v22 dropping h_v11 h_v17 h_v18 h_v19 hinv3 s3 v11 v17 v18 v19
  pat_same v21 v23 with h_v21 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  pat_same v22 a1 with h_v22 h_a1 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v21 h_v22 h_v23 hinv4 s4 v21 v22 v23
  pat_same v4 v24 with h_v4 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_suffixof_eq.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 dropping h_v24 h_v4 hinv5 s5 v24 v4
  store_step with CtorSpec.eo_str_2esuffixof.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_v25 dropping hinv6 s6
  store_step with Store.apply_rep s7 v26 a0 _ _ hinv7 h64 h_v26 h_a0 (by ns_tac) (by ns_tac) as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a0 h_a1 h_v25 dropping h_v26 hinv7 s7 v26
  store_step with Store.apply_rep s8 v27 a1 _ _ hinv8 h64 h_v27 h_a1 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a0 h_a1 h_v25 dropping h_v27 hinv8 s8 v27
  store_step with Store.apply_rep s9 v25 v28 _ _ hinv9 h64 h_v25 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_a0 h_a1 dropping h_v25 h_v28 hinv9 s9 v25 v28
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_a0 h_a1 h_v29 dropping hinv10 s10
  store_step with Store.apply_rep s11 v30 a0 _ _ hinv11 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_a1 h_v29 dropping h_a0 h_v30 hinv11 s11 v30
  store_step with Store.apply_rep s12 v31 a1 _ _ hinv12 h64 h_v31 h_a1 (by ns_tac) (by ns_tac) as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_v29 dropping h_a1 h_v31 hinv12 s12 v31
  store_step with Store.apply_rep s13 v29 v32 _ _ hinv13 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying dropping h_v29 h_v32 hinv13 s13 v29 v32
  case_done hinv14 hG with h_v33 in EoCases.__eo_prog_str_suffixof_eq.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v21 hn_v22

/-- logos's `__eo_prog_str_suffixof_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsuffixof_2deq.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_suffixof_eq x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_suffixof_eq.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_suffixof_eq
  unfold EoCases.__eo_prog_str_suffixof_eq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsuffixof_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dsuffixof_2deq s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_suffixof_eq x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsuffixof_2deq.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dsuffixof_2deq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2deq_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_suffixof_eq.case_0

theorem eo__24eo_5fprog_5fstr_2dsuffixof_2deq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsuffixof_2deq.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dsuffixof_2deq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsuffixof_2deq s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_suffixof_eq x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsuffixof_2deq_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2done s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_suffixof_one.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_suffixof_one.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2done
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_suffixof_one.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_suffixof_one.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_suffixof_one.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_suffixof_one.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_suffixof_one.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_suffixof_one.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_suffixof_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_suffixof_one.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 dropping h_v13 h_v4 hinv3 s3 v13 v4
  store_step with CtorSpec.eo_str_2esuffixof.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_v14 dropping hinv4 s4
  store_step with Store.apply_rep s5 v15 a0 _ _ hinv5 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_v14 dropping h_v15 hinv5 s5 v15
  store_step with Store.apply_rep s6 v16 a1 _ _ hinv6 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_v14 dropping h_v16 hinv6 s6 v16
  store_step with Store.apply_rep s7 v14 v17 _ _ hinv7 h64 h_v14 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v14 h_v17 hinv7 s7 v14 v17
  store_step with CtorSpec.eo_str_2econtains.constant s8 hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_v18 dropping hinv8 s8
  store_step with Store.apply_rep s9 v19 a1 _ _ hinv9 h64 h_v19 h_a1 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_v18 dropping h_a1 h_v19 hinv9 s9 v19
  store_step with Store.apply_rep s10 v20 a0 _ _ hinv10 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_v18 dropping h_a0 h_v20 hinv10 s10 v20
  store_step with Store.apply_rep s11 v18 v21 _ _ hinv11 h64 h_v18 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying dropping h_v18 h_v21 hinv11 s11 v18 v21
  case_done hinv12 hG with h_v22 in EoCases.__eo_prog_str_suffixof_one.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- logos's `__eo_prog_str_suffixof_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsuffixof_2done.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_suffixof_one x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_suffixof_one.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_suffixof_one
  unfold EoCases.__eo_prog_str_suffixof_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsuffixof_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dsuffixof_2done s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_suffixof_one x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsuffixof_2done.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dsuffixof_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsuffixof_2done_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_suffixof_one.case_0

theorem eo__24eo_5fprog_5fstr_2dsuffixof_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsuffixof_2done.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dsuffixof_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsuffixof_2done s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_suffixof_one x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsuffixof_2done_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_int_concat_neg_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_int_concat_neg_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with CtorSpec.eo_str_2eto_5fint.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v20 h_v21 dropping h_a4 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v25 h_v31 h_v32 dropping h_v27 h_v28 h_v29 hinv5 s5 v27 v28 v29
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  pat_same v32 a1 with h_v32 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 h_v25 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v25 v34 with h_v25 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with Store.literal_boolean_spec s7 false hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 dropping h_v25 h_v34 hinv7 s7 v25 v34
  pat_same v18 v35 with h_v18 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v18 h_v35 hinv8 s8 v18 v35
  store_step with CtorSpec.eo_str_2eto_5fint.constant s9 hinv9 h64 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v36 dropping hinv9 s9
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_v36 h_v37 dropping hinv10 s10
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_v36 h_v37 h_v38 dropping hinv11 s11
  store_step with Store.apply_rep s12 v39 a1 _ _ hinv12 h64 h_v39 h_a1 (by ns_tac) (by ns_tac) as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_a2 h_v36 h_v37 h_v38 dropping h_a1 h_v39 hinv12 s12 v39
  store_step with Store.apply_rep s13 v40 a2 _ _ hinv13 h64 h_v40 h_a2 (by ns_tac) (by ns_tac) as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_v36 h_v37 h_v38 dropping h_a2 h_v40 hinv13 s13 v40
  step as ⟨e_v42, he_v42⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s14 e_v42 (by rw [he_v42]; rfl) h_v38 h_a0 h_v41 hinv14 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_v36 h_v37 dropping h_a0 h_v38 h_v41 he_v42 hinv14 e_v42 s14 v38 v41
  store_step with Store.apply_mk_rep s15 v37 v42 _ _ hinv15 h64 h_v37 h_v42 as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_v36 dropping h_v37 h_v42 hinv15 s15 v37 v42
  store_step with Store.apply_mk_rep s16 v36 v43 _ _ hinv16 h64 h_v36 h_v43 as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying dropping h_v36 h_v43 hinv16 s16 v36 v43
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s17 1#u32 (-1) (by rfl) hinv17 h64 as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_v44 dropping hinv17 s17
  store_step with Store.apply_mk_rep s18 v44 v45 _ _ hinv18 h64 h_v44 h_v45 as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying dropping h_v44 h_v45 hinv18 s18 v44 v45
  case_done hinv19 hG with h_v46 in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32

/-- logos's `__eo_prog_str_to_int_concat_neg_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_to_int_concat_neg_one x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_int_concat_neg_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_int_concat_neg_one
  unfold EoCases.__eo_prog_str_to_int_concat_neg_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_int_concat_neg_one x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_to_int_concat_neg_one.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_to_int_concat_neg_one x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_lower_concat.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_lower_concat.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2eto_5flower.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_str_2eto_5flower.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v10 v12 _ _ hinv13 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_v9 dropping h_v10 h_v12 hinv13 s13 v10 v12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2eto_5flower.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a1 _ _ hinv18 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a1 h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v18 a2 _ _ hinv19 h64 h_v18 h_a2 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a2 h_v18 hinv19 s19 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v20 (by rw [he_v20]; rfl) h_v16 h_v19 hinv20 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 dropping h_v16 h_v19 he_v20 hinv20 e_v20 s20 v16 v19
  store_step with Store.apply_mk_rep s21 v15 v20 _ _ hinv21 h64 h_v15 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v9 h_v13 h_v14 dropping h_v15 h_v20 hinv21 s21 v15 v20
  store_step with Store.apply_mk_rep s22 v14 v21 _ _ hinv22 h64 h_v14 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v9 h_v13 dropping h_v14 h_v21 hinv22 s22 v14 v21
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s23 _ _ rfl hinv23 h64 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v9 h_v13 h_v22 dropping hinv23 s23
  store_step with Store.apply_mk_rep s24 v22 v23 _ _ hinv24 h64 h_v22 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v9 h_v13 dropping h_v22 h_v23 hinv24 s24 v22 v23
  store_step with Store.apply_mk_rep s25 v13 v24 _ _ hinv25 h64 h_v13 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v9 dropping h_v13 h_v24 hinv25 s25 v13 v24
  store_step with Store.apply_mk_rep s26 v9 v25 _ _ hinv26 h64 h_v9 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying dropping h_v25 h_v9 hinv26 s26 v25 v9
  case_done hinv27 hG with h_v26 in EoCases.__eo_prog_str_to_lower_concat.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_to_lower_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_to_lower_concat x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_lower_concat.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_lower_concat
  unfold EoCases.__eo_prog_str_to_lower_concat.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_lower_concat x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_to_lower_concat.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_to_lower_concat x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_lower_from_int.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_lower_from_int.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2eto_5flower.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv8 s8 v5 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_str_to_lower_from_int.case_0 using hn_a0

/-- logos's `__eo_prog_str_to_lower_from_int` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_to_lower_from_int x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_lower_from_int.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_lower_from_int
  unfold EoCases.__eo_prog_str_to_lower_from_int.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_lower_from_int x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_to_lower_from_int.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_to_lower_from_int x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_lower_idem.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_lower_idem.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2eto_5flower.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2eto_5flower.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_str_2eto_5flower.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv8 s8 v5 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_str_to_lower_idem.case_0 using hn_a0

/-- logos's `__eo_prog_str_to_lower_idem` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2didem.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_to_lower_idem x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_lower_idem.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_lower_idem
  unfold EoCases.__eo_prog_str_to_lower_idem.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_lower_idem x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dlower_2didem.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_to_lower_idem.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2didem_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dlower_2didem.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dto_2dlower_2didem
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_to_lower_idem x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_lower_len.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_lower_len.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2eto_5flower.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv8 s8 v5 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_str_to_lower_len.case_0 using hn_a0

/-- logos's `__eo_prog_str_to_lower_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_to_lower_len x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_lower_len.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_lower_len
  unfold EoCases.__eo_prog_str_to_lower_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_lower_len x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_to_lower_len.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_to_lower_len x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_lower_upper.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_lower_upper.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_str_2eto_5flower.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with CtorSpec.eo_str_2eto_5flower.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv8 s8 v5 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_str_to_lower_upper.case_0 using hn_a0

/-- logos's `__eo_prog_str_to_lower_upper` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_to_lower_upper x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_lower_upper.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_lower_upper
  unfold EoCases.__eo_prog_str_to_lower_upper.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_lower_upper x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_to_lower_upper.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_to_lower_upper x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_to_upper_concat.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_to_upper_concat.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with Store.apply_rep s9 v0 v8 _ _ hinv9 h64 h_v0 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v8 hinv9 s9 v0 v8
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v10 v12 _ _ hinv13 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_v9 dropping h_v10 h_v12 hinv13 s13 v10 v12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a1 _ _ hinv18 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a2 h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a1 h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v18 a2 _ _ hinv19 h64 h_v18 h_a2 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 h_v16 dropping h_a2 h_v18 hinv19 s19 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v20 (by rw [he_v20]; rfl) h_v16 h_v19 hinv20 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v9 h_v13 h_v14 h_v15 dropping h_v16 h_v19 he_v20 hinv20 e_v20 s20 v16 v19
  store_step with Store.apply_mk_rep s21 v15 v20 _ _ hinv21 h64 h_v15 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v9 h_v13 h_v14 dropping h_v15 h_v20 hinv21 s21 v15 v20
  store_step with Store.apply_mk_rep s22 v14 v21 _ _ hinv22 h64 h_v14 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v9 h_v13 dropping h_v14 h_v21 hinv22 s22 v14 v21
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s23 _ _ rfl hinv23 h64 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v9 h_v13 h_v22 dropping hinv23 s23
  store_step with Store.apply_mk_rep s24 v22 v23 _ _ hinv24 h64 h_v22 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v9 h_v13 dropping h_v22 h_v23 hinv24 s24 v22 v23
  store_step with Store.apply_mk_rep s25 v13 v24 _ _ hinv25 h64 h_v13 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v9 dropping h_v13 h_v24 hinv25 s25 v13 v24
  store_step with Store.apply_mk_rep s26 v9 v25 _ _ hinv26 h64 h_v9 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying dropping h_v25 h_v9 hinv26 s26 v25 v9
  case_done hinv27 hG with h_v26 in EoCases.__eo_prog_str_to_upper_concat.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_to_upper_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_to_upper_concat x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_to_upper_concat.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_to_upper_concat
  unfold EoCases.__eo_prog_str_to_upper_concat.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_to_upper_concat x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_to_upper_concat.case_0

theorem eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_to_upper_concat x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
