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

theorem case_0_eo__24eo_5fmk_5fpremise_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.and] x_a0) (hg_a2 : StateOK x_a2) :
    case_0_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_mk_premise_list.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_mk_premise_list.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fmk_5fpremise_5flist
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl
  · skip
    store_step with CtorSpec.eo__24emb_5findl_2enil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
    pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_mk_premise_list.case_0
    store_step with CtorSpec.eo__24emb_5fBool.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_a1 h_v0 hinv1 s1 v0
    store_step with ih.eo__24eo_5fnil s2 a0 v1 _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a0 h_v1 hinv2 s2 v1
    case_done hinv3 hG with h_v2 in EoCases.__eo_mk_premise_list.case_0 using

/-- Case 0 of `$eo_mk_premise_list`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fmk_5fpremise_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.and] x_a0) (hg_a2 : StateOK x_a2) :
    try_0_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_mk_premise_list.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_mk_premise_list.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fmk_5fpremise_5flist
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5findl_2enil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CIndexList.nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CIndexList, Embed.enc_CIndexList])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_mk_premise_list.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fmk_5fpremise_5flist_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hg_a2

theorem case_1_eo__24eo_5fmk_5fpremise_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.and] x_a0) (hg_a2 : StateOK x_a2) :
    case_1_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_mk_premise_list.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_mk_premise_list.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5fmk_5fpremise_5flist
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl
  · skip
    pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_mk_premise_list.case_1
    store_step with ih.eo__24eo_5fstate_5fproven_5fnth s a2 v1 _ _ hinv h64 hrem h_a2 h_v1 (by good_tac) as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_a1 h_v1 v1
    have hn_v3 := state_proven_nth_ne_stuck_of h_v3 (by good_tac)
    store_step with ih.eo__24eo_5fmk_5fpremise_5flist s1 a0 v2 a2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v2 h_a2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) (by good_tac) as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v3 dropping h_a2 h_v2 hinv1 s1 v2
    step as ⟨e_v5, he_v5⟩
    store_step with Store.builtin_spec_cons n ih.eo__24eo_5fis_5flist_5fnil s2 e_v5 (by rw [he_v5]; rfl) h_a0 h_v3 h_v4 (by ns_tac) hinv2 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_a0 h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
    case_done hinv3 hG with h_v5 in EoCases.__eo_mk_premise_list.case_1 using hn_v3

/-- Case 1 of `$eo_mk_premise_list`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5fmk_5fpremise_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.and] x_a0) (hg_a2 : StateOK x_a2) :
    try_1_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_mk_premise_list.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_mk_premise_list.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_1_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 = case_1_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 from by
    unfold try_1_eo__24eo_5fmk_5fpremise_5flist case_1_eo__24eo_5fmk_5fpremise_5flist
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_1_eo__24eo_5fmk_5fpremise_5flist_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hg_a2

/-- logos's `__eo_mk_premise_list` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fmk_5fpremise_5flist.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_mk_premise_list x_a0 x_a1 x_a2 =
      (firstSome [EoCases.__eo_mk_premise_list.case_0 x_a0 x_a1 x_a2, EoCases.__eo_mk_premise_list.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_mk_premise_list
  unfold EoCases.__eo_mk_premise_list.case_0 EoCases.__eo_mk_premise_list.case_1
  logos_eq

theorem body_eo__24eo_5fmk_5fpremise_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.and] x_a0) (hg_a2 : StateOK x_a2) :
    body_eo__24eo_5fmk_5fpremise_5flist s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_mk_premise_list x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fmk_5fpremise_5flist.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fmk_5fpremise_5flist
  have hG := Store.Grows.refl s
  case_step with try_0_eo__24eo_5fmk_5fpremise_5flist_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hg_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using
  case_step with try_1_eo__24eo_5fmk_5fpremise_5flist_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hg_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__eo_mk_premise_list.case_0 EoCases.__eo_mk_premise_list.case_1

theorem eo__24eo_5fmk_5fpremise_5flist_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fmk_5fpremise_5flist.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hg_a2
  unfold eo__24eo_5fmk_5fpremise_5flist
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fmk_5fpremise_5flist s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_mk_premise_list x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fmk_5fpremise_5flist_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) hg_a0 hg_a2))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_0
  store_step with ih.eo__24eo_5fnil_5f_40_40TypedList_2econs s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_0 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 0 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40TypedList_2econs as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_1
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_1 using hn_a0 hn_a1

/-- Case 1 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_or as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.or) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_1
  · simp only [ite_true]
    exact case_1_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_2
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_2 using hn_a0 hn_a1

/-- Case 2 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_2_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_and as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.and) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_2
  · simp only [ite_true]
    exact case_2_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__2b.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_3
  store_step with ih.eo__24eo_5fnil_5f_2b s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_3 using hn_a0 hn_a1

/-- Case 3 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_3_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_3_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__2b as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.plus) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_3
  · simp only [ite_true]
    exact case_3_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_4_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_4_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__2a.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_4
  store_step with ih.eo__24eo_5fnil_5f_2a s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_4 using hn_a0 hn_a1

/-- Case 4 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_4_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_4_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__2a as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.mult) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_4
  · simp only [ite_true]
    exact case_4_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_5_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_5_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_concat.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_5
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_5 using hn_a0 hn_a1

/-- Case 5 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_5_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_5_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_concat as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.concat) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_5
  · simp only [ite_true]
    exact case_5_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_6_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_6_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_6 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_6 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_bvand.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_6
  store_step with ih.eo__24eo_5fnil_5fbvand s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_6 using hn_a0 hn_a1

/-- Case 6 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_6_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_6_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_6 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_6 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_6_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_bvand as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.bvand) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_6
  · simp only [ite_true]
    exact case_6_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_7_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_7_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_7 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_bvor.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_7
  store_step with ih.eo__24eo_5fnil_5fbvor s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_7 using hn_a0 hn_a1

/-- Case 7 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_7_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_7_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_7 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_7_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_bvor as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.bvor) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_7
  · simp only [ite_true]
    exact case_7_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_8_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_8_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_8 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_8 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_bvxor.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_8
  store_step with ih.eo__24eo_5fnil_5fbvxor s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_8 using hn_a0 hn_a1

/-- Case 8 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_8_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_8_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_8 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_8 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_8_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_bvxor as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.bvxor) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_8
  · simp only [ite_true]
    exact case_8_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_9_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_9_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_9 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_9 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_bvadd.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_9
  store_step with ih.eo__24eo_5fnil_5fbvadd s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_9 using hn_a0 hn_a1

/-- Case 9 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_9_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_9_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_9 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_9 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_9_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_bvadd as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.bvadd) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_9
  · simp only [ite_true]
    exact case_9_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_10_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_10_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_10 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_10 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_bvmul.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_10
  store_step with ih.eo__24eo_5fnil_5fbvmul s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_10 using hn_a0 hn_a1

/-- Case 10 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_10_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_10_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_10 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_10 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_10_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_bvmul as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.bvmul) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_10
  · simp only [ite_true]
    exact case_10_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_11_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_11_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_11 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_11 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40from_5fbools.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_11
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_11 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 11 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_11_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_11_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_11 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_11 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_11_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40from_5fbools as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at_from_bools) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_11
  · simp only [ite_true]
    exact case_11_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_12_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_12_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_12 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_12 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_12
  store_step with ih.eo__24eo_5fnil_5fstr_2e_2b_2b s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_12 using hn_a0 hn_a1

/-- Case 12 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_12_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_12_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_12 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_12 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_12_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.str_concat) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_12
  · simp only [ite_true]
    exact case_12_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_13_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_13_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_13 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_13 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_13
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_v1 h_v2 hinv3 s3 v1 v2
  case_done hinv4 hG with h_v3 in EoCases.__eo_nil.case_13 using hn_a0 hn_a1

/-- Case 13 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_13_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_13_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_13 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_13 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_13_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_concat) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_13
  · simp only [ite_true]
    exact case_13_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_14_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_14_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_14 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_14 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_14
  store_step with CtorSpec.eo_re_2eall.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_14 using hn_a0 hn_a1

/-- Case 14 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_14_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_14_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_14 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_14 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_14_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_inter) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_14
  · simp only [ite_true]
    exact case_14_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_15_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_15_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_15 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_15 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_15
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_15 using hn_a0 hn_a1

/-- Case 15 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_15_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_15_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_15 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_15 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_15_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_union) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_15
  · simp only [ite_true]
    exact case_15_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_16_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_16_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_16 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_16 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_16_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Tuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_16
  store_step with CtorSpec.eo_UnitTuple.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_16 using hn_a0 hn_a1

/-- Case 16 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_16_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_16_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_16 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_16 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_16_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_Tuple as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.Tuple) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_16
  · simp only [ite_true]
    exact case_16_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_17_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_17_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_17 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_17 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_17_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_tuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_17
  store_step with CtorSpec.eo_tuple_2eunit.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_17 using hn_a0 hn_a1

/-- Case 17 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_17_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_17_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_17 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_17 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_17_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_tuple as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.tuple) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_17
  · simp only [ite_true]
    exact case_17_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_18_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_18_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_18 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_18 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_18_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_18
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil.case_18 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 18 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_18_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_18_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_18 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_18 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_18_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_18
  · simp only [ite_true]
    exact case_18_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_19_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_19_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_19 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_19 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_19_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_nil.case_19
  store_step with CtorSpec.eo__24eo_5fList.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_nil.case_19
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__eo_nil.case_19 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 19 of `$eo_nil`, called behind the test of its first pattern. -/
theorem try_19_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_19_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil.case_19 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_19 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_19_eo__24eo_5fnil
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.__eo_List_cons) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil.case_19
  · simp only [ite_true]
    exact case_19_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem cases_0_0_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_0 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_1 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_2 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_3 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_4 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_5 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_6 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  group_step with try_0_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [] ++ [EoCases.__eo_nil.case_0 x_a0 x_a1] ++ [EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0 hn_a1
  group_step with try_1_eo__24eo_5fnil_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1] ++ [EoCases.__eo_nil.case_1 x_a0 x_a1] ++ [EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hn_a1 hl_0
  group_step with try_2_eo__24eo_5fnil_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1] ++ [EoCases.__eo_nil.case_2 x_a0 x_a1] ++ [EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hn_a1 hl_0 hl_1
  group_step with try_3_eo__24eo_5fnil_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1] ++ [EoCases.__eo_nil.case_3 x_a0 x_a1] ++ [EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2
  group_step with try_4_eo__24eo_5fnil_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1] ++ [EoCases.__eo_nil.case_4 x_a0 x_a1] ++ [EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3
  group_step with try_5_eo__24eo_5fnil_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1] ++ [EoCases.__eo_nil.case_5 x_a0 x_a1] ++ [EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with try_6_eo__24eo_5fnil_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1] ++ [EoCases.__eo_nil.case_6 x_a0 x_a1] ++ [EoCases.__eo_nil.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with try_7_eo__24eo_5fnil_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1] ++ [EoCases.__eo_nil.case_7 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_8 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_9 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_10 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_11 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_12 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_13 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_14 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_15 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  group_step with try_8_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [] ++ [EoCases.__eo_nil.case_8 x_a0 x_a1] ++ [EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0 hn_a1
  group_step with try_9_eo__24eo_5fnil_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1] ++ [EoCases.__eo_nil.case_9 x_a0 x_a1] ++ [EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hn_a1 hl_8
  group_step with try_10_eo__24eo_5fnil_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1] ++ [EoCases.__eo_nil.case_10 x_a0 x_a1] ++ [EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hn_a1 hl_8 hl_9
  group_step with try_11_eo__24eo_5fnil_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1] ++ [EoCases.__eo_nil.case_11 x_a0 x_a1] ++ [EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hn_a1 hl_8 hl_9 hl_10
  group_step with try_12_eo__24eo_5fnil_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1] ++ [EoCases.__eo_nil.case_12 x_a0 x_a1] ++ [EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0 hn_a1 hl_8 hl_9 hl_10 hl_11
  group_step with try_13_eo__24eo_5fnil_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1] ++ [EoCases.__eo_nil.case_13 x_a0 x_a1] ++ [EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_13⟩ using hn_a0 hn_a1 hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with try_14_eo__24eo_5fnil_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1] ++ [EoCases.__eo_nil.case_14 x_a0 x_a1] ++ [EoCases.__eo_nil.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_14⟩ using hn_a0 hn_a1 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with try_15_eo__24eo_5fnil_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] = [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1] ++ [EoCases.__eo_nil.case_15 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hn_a0 hn_a1 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_0_2_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_2_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil.case_16 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_17 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_18 x_a0 x_a1 = none ∧ EoCases.__eo_nil.case_19 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  group_step with try_16_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [] ++ [EoCases.__eo_nil.case_16 x_a0 x_a1] ++ [EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] from rfl)
    otherwise ⟨hl_16⟩ using hn_a0 hn_a1
  group_step with try_17_eo__24eo_5fnil_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [EoCases.__eo_nil.case_16 x_a0 x_a1] ++ [EoCases.__eo_nil.case_17 x_a0 x_a1] ++ [EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] from rfl)
    otherwise ⟨hl_17⟩ using hn_a0 hn_a1 hl_16
  group_step with try_18_eo__24eo_5fnil_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1] ++ [EoCases.__eo_nil.case_18 x_a0 x_a1] ++ [EoCases.__eo_nil.case_19 x_a0 x_a1] from rfl)
    otherwise ⟨hl_18⟩ using hn_a0 hn_a1 hl_16 hl_17
  group_step with try_19_eo__24eo_5fnil_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1] ++ [EoCases.__eo_nil.case_19 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_19⟩ using hn_a0 hn_a1 hl_16 hl_17 hl_18
  group_none hinv4 hG with ⟨hl_16, hl_17, hl_18, hl_19⟩

/-- logos's `__eo_nil` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_nil x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1, EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1, EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil
  unfold EoCases.__eo_nil.case_0 EoCases.__eo_nil.case_1 EoCases.__eo_nil.case_2 EoCases.__eo_nil.case_3 EoCases.__eo_nil.case_4 EoCases.__eo_nil.case_5 EoCases.__eo_nil.case_6 EoCases.__eo_nil.case_7 EoCases.__eo_nil.case_8 EoCases.__eo_nil.case_9 EoCases.__eo_nil.case_10 EoCases.__eo_nil.case_11 EoCases.__eo_nil.case_12 EoCases.__eo_nil.case_13 EoCases.__eo_nil.case_14 EoCases.__eo_nil.case_15 EoCases.__eo_nil.case_16 EoCases.__eo_nil.case_17 EoCases.__eo_nil.case_18 EoCases.__eo_nil.case_19
  logos_eq

theorem body_eo__24eo_5fnil_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fnil
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  body_group_step with cases_0_0_eo__24eo_5fnil_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1, EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1, EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [] ++ [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] ++ [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1, EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hn_a1
  body_group_step with cases_0_1_eo__24eo_5fnil_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1, EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1, EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1] ++ [EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] ++ [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_group_step with cases_0_2_eo__24eo_5fnil_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1, EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1, EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] = [EoCases.__eo_nil.case_0 x_a0 x_a1, EoCases.__eo_nil.case_1 x_a0 x_a1, EoCases.__eo_nil.case_2 x_a0 x_a1, EoCases.__eo_nil.case_3 x_a0 x_a1, EoCases.__eo_nil.case_4 x_a0 x_a1, EoCases.__eo_nil.case_5 x_a0 x_a1, EoCases.__eo_nil.case_6 x_a0 x_a1, EoCases.__eo_nil.case_7 x_a0 x_a1, EoCases.__eo_nil.case_8 x_a0 x_a1, EoCases.__eo_nil.case_9 x_a0 x_a1, EoCases.__eo_nil.case_10 x_a0 x_a1, EoCases.__eo_nil.case_11 x_a0 x_a1, EoCases.__eo_nil.case_12 x_a0 x_a1, EoCases.__eo_nil.case_13 x_a0 x_a1, EoCases.__eo_nil.case_14 x_a0 x_a1, EoCases.__eo_nil.case_15 x_a0 x_a1] ++ [EoCases.__eo_nil.case_16 x_a0 x_a1, EoCases.__eo_nil.case_17 x_a0 x_a1, EoCases.__eo_nil.case_18 x_a0 x_a1, EoCases.__eo_nil.case_19 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_16, hl_17, hl_18, hl_19⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15
  body_stuck hinv3 hG using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 in EoCases.__eo_nil.case_0 EoCases.__eo_nil.case_1 EoCases.__eo_nil.case_2 EoCases.__eo_nil.case_3 EoCases.__eo_nil.case_4 EoCases.__eo_nil.case_5 EoCases.__eo_nil.case_6 EoCases.__eo_nil.case_7 EoCases.__eo_nil.case_8 EoCases.__eo_nil.case_9 EoCases.__eo_nil.case_10 EoCases.__eo_nil.case_11 EoCases.__eo_nil.case_12 EoCases.__eo_nil.case_13 EoCases.__eo_nil.case_14 EoCases.__eo_nil.case_15 EoCases.__eo_nil.case_16 EoCases.__eo_nil.case_17 EoCases.__eo_nil.case_18 EoCases.__eo_nil.case_19

theorem eo__24eo_5fnil_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fnil
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_nil x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5f_2a_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5f_2a s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_mult.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_mult.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5f_2a
  have hG := Store.Grows.refl s
  store_step with ih.eo__24arith_5fmk_5fone s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  case_done hinv1 hG with h_v0 in EoCases.__eo_nil_mult.case_0 using hn_a0

/-- logos's `__eo_nil_mult` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5f_2a.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_mult x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_mult.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_mult
  unfold EoCases.__eo_nil_mult.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5f_2a_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5f_2a s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_mult x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5f_2a.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5f_2a
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fnil_5f_2a_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_mult.case_0

theorem eo__24eo_5fnil_5f_2a_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5f_2a.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5f_2a
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5f_2a s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_mult x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5f_2a_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5f_2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5f_2b s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_plus.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_plus.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5f_2b
  have hG := Store.Grows.refl s
  store_step with ih.eo__24arith_5fmk_5fzero s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  case_done hinv1 hG with h_v0 in EoCases.__eo_nil_plus.case_0 using hn_a0

/-- logos's `__eo_nil_plus` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5f_2b.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_plus x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_plus.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_plus
  unfold EoCases.__eo_nil_plus.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5f_2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5f_2b s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_plus x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5f_2b.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5f_2b
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fnil_5f_2b_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_plus.case_0

theorem eo__24eo_5fnil_5f_2b_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5f_2b.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5f_2b
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5f_2b s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_plus x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5f_2b_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5f_40_40TypedList_2econs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5f_40_40TypedList_2econs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil__at__at_TypedList_cons.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil__at__at_TypedList_cons.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5f_40_40TypedList_2econs
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with Store.apply_rep s1 v0 a0 _ _ hinv1 h64 h_v0 h_a0 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_nil__at__at_TypedList_cons.case_0 using hn_a0

/-- logos's `__eo_nil__at__at_TypedList_cons` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5f_40_40TypedList_2econs.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil__at__at_TypedList_cons x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil__at__at_TypedList_cons.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil__at__at_TypedList_cons
  unfold EoCases.__eo_nil__at__at_TypedList_cons.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5f_40_40TypedList_2econs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5f_40_40TypedList_2econs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil__at__at_TypedList_cons x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5f_40_40TypedList_2econs.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5f_40_40TypedList_2econs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fnil_5f_40_40TypedList_2econs_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil__at__at_TypedList_cons.case_0

theorem eo__24eo_5fnil_5f_40_40TypedList_2econs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5f_40_40TypedList_2econs.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5f_40_40TypedList_2econs
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5f_40_40TypedList_2econs s1 a0) (fun s' t => Represents.rep s' t (__eo_nil__at__at_TypedList_cons x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5f_40_40TypedList_2econs_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5fbvadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5fbvadd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvadd.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvadd.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5fbvadd
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_nil_bvadd.case_0
  store_step with CtorSpec.eo_BitVec.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_nil_bvadd.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_bin s2 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv2 e_v5 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_nil_bvadd.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$eo_nil_bvadd`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_5fbvadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil_5fbvadd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvadd.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvadd.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil_5fbvadd
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_BitVec as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.BitVec) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil_bvadd.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_5fbvadd_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_nil_bvadd` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5fbvadd.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_bvadd x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_bvadd.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_bvadd
  unfold EoCases.__eo_nil_bvadd.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5fbvadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5fbvadd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_bvadd x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5fbvadd.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5fbvadd
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fnil_5fbvadd_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_bvadd.case_0

theorem eo__24eo_5fnil_5fbvadd_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5fbvadd.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5fbvadd
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5fbvadd s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_bvadd x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5fbvadd_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5fbvand_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5fbvand s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvand.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvand.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5fbvand
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_nil_bvand.case_0
  store_step with CtorSpec.eo_BitVec.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_nil_bvand.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_bin s2 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv2 e_v5 s2 v2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_not s3 e_v6 (by rw [he_v6]; rfl) h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_nil_bvand.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$eo_nil_bvand`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_5fbvand_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil_5fbvand s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvand.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvand.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil_5fbvand
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_BitVec as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.BitVec) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil_bvand.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_5fbvand_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_nil_bvand` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5fbvand.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_bvand x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_bvand.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_bvand
  unfold EoCases.__eo_nil_bvand.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5fbvand_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5fbvand s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_bvand x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5fbvand.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5fbvand
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fnil_5fbvand_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_bvand.case_0

theorem eo__24eo_5fnil_5fbvand_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5fbvand.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5fbvand
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5fbvand s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_bvand x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5fbvand_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5fbvmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5fbvmul s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvmul.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvmul.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5fbvmul
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_nil_bvmul.case_0
  store_step with CtorSpec.eo_BitVec.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_nil_bvmul.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 1#u32 (1) (by rfl) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_bin s2 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv2 e_v5 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_nil_bvmul.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$eo_nil_bvmul`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_5fbvmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil_5fbvmul s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvmul.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvmul.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil_5fbvmul
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_BitVec as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.BitVec) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil_bvmul.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_5fbvmul_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_nil_bvmul` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5fbvmul.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_bvmul x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_bvmul.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_bvmul
  unfold EoCases.__eo_nil_bvmul.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5fbvmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5fbvmul s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_bvmul x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5fbvmul.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5fbvmul
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fnil_5fbvmul_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_bvmul.case_0

theorem eo__24eo_5fnil_5fbvmul_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5fbvmul.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5fbvmul
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5fbvmul s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_bvmul x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5fbvmul_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5fbvor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5fbvor s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvor.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvor.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5fbvor
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_nil_bvor.case_0
  store_step with CtorSpec.eo_BitVec.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_nil_bvor.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_bin s2 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv2 e_v5 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_nil_bvor.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$eo_nil_bvor`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_5fbvor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil_5fbvor s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvor.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvor.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil_5fbvor
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_BitVec as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.BitVec) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil_bvor.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_5fbvor_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_nil_bvor` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5fbvor.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_bvor x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_bvor.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_bvor
  unfold EoCases.__eo_nil_bvor.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5fbvor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5fbvor s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_bvor x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5fbvor.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5fbvor
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fnil_5fbvor_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_bvor.case_0

theorem eo__24eo_5fnil_5fbvor_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5fbvor.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5fbvor
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5fbvor s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_bvor x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5fbvor_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5fbvxor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5fbvxor s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvxor.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvxor.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5fbvxor
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_nil_bvxor.case_0
  store_step with CtorSpec.eo_BitVec.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_nil_bvxor.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_bin s2 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv2 e_v5 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_nil_bvxor.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$eo_nil_bvxor`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_5fbvxor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil_5fbvxor s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_bvxor.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_bvxor.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil_5fbvxor
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_BitVec as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.BitVec) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil_bvxor.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_5fbvxor_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_nil_bvxor` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5fbvxor.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_bvxor x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_bvxor.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_bvxor
  unfold EoCases.__eo_nil_bvxor.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5fbvxor_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5fbvxor s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_bvxor x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5fbvxor.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5fbvxor
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fnil_5fbvxor_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_bvxor.case_0

theorem eo__24eo_5fnil_5fbvxor_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5fbvxor.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5fbvxor
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5fbvxor s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_bvxor x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5fbvxor_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fnil_5fstr_2e_2b_2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fnil_5fstr_2e_2b_2b s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_str_concat.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_str_concat.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fnil_5fstr_2e_2b_2b
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_nil_str_concat.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_nil_str_concat.case_0
  store_step with CtorSpec.eo_Seq.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with Store.apply_rep s2 v4 v2 _ _ hinv2 h64 h_v4 h_v2 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  store_step with ih.eo__24seq_5fempty s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v5 hinv3 s3 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_nil_str_concat.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$eo_nil_str.++`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fnil_5fstr_2e_2b_2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fnil_5fstr_2e_2b_2b s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_nil_str_concat.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_nil_str_concat.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fnil_5fstr_2e_2b_2b
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_nil_str_concat.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fnil_5fstr_2e_2b_2b_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_nil_str_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fnil_5fstr_2e_2b_2b.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_nil_str_concat x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_nil_str_concat.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_nil_str_concat
  unfold EoCases.__eo_nil_str_concat.case_0
  logos_eq

theorem body_eo__24eo_5fnil_5fstr_2e_2b_2b_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fnil_5fstr_2e_2b_2b s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_nil_str_concat x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fnil_5fstr_2e_2b_2b.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fnil_5fstr_2e_2b_2b
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fnil_5fstr_2e_2b_2b_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_nil_str_concat.case_0

theorem eo__24eo_5fnil_5fstr_2e_2b_2b_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fnil_5fstr_2e_2b_2b.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fnil_5fstr_2e_2b_2b
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fnil_5fstr_2e_2b_2b s1 a0) (fun s' t => Represents.rep s' t (__eo_nil_str_concat x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fnil_5fstr_2e_2b_2b_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fabsorb_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fabsorb s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_absorb.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_absorb.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fabsorb
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_absorb.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_absorb.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_absorb.case_0
  store_step with ih.eo__24get_5fzero s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  have h_req_v14 := (show requires_1_eo__24eo_5fprog_5fabsorb s2 v7 v2 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24eo_5fprog_5fabsorb
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same v7 v2 with h_v7 h_v2 using hinv2 hG
    req_stuck h_v7 as hq_v7 using hinv2 hG
    store_step with ih.eo__24is_5fabsorb s2 v5 v2 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
    store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
    have h_req_v13 := (show requires_0_eo__24eo_5fprog_5fabsorb s4 v8 v9 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_0_eo__24eo_5fprog_5fabsorb
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s4
      req_same v8 v9 with h_v8 h_v9 using hinv4 hG
      req_stuck h_v8 as hq_v8 using hinv4 hG
      store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v8 h_v9 hinv4 s4 v8 v9
      store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v5 hinv5 s5 v10 v5
      store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v11 h_v2 hinv6 s6 v11 v2
      req_done hinv7 hG with h_v12 using hq_v8)
    store_step with h_req_v13 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_req_v13 h_v2 h_v5 h_v8 h_v9 hinv4 s4 v2 v5 v8 v9
    req_done hinv8 hG with h_v13 using hq_v7)
  store_step with h_req_v14 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_req_v14 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv9 hG with h_v14 in EoCases.__eo_prog_absorb.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_absorb`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fabsorb_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fabsorb s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_absorb.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_absorb.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fabsorb
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_absorb.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fabsorb_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_absorb` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fabsorb.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_absorb x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_absorb.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_absorb
  unfold EoCases.__eo_prog_absorb.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fabsorb_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fabsorb s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_absorb x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fabsorb.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fabsorb
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fabsorb_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_absorb.case_0

theorem eo__24eo_5fprog_5fabsorb_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fabsorb.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fabsorb
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fabsorb s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_absorb x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fabsorb_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5faci_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5faci_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_aci_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_aci_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5faci_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_aci_norm.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_aci_norm.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_aci_norm.case_0
  store_step with ih.eo__24get_5faci_5fnormal_5fform s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24aci_5fnorm_5feq s2 v7 v2 _ _ hinv2 h64 (hG.rem hrem) h_v7 h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  have h_ite_v17 := (show if_1_eo__24eo_5fprog_5faci_5fnorm s3 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24eo_5fprog_5faci_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
    · ite_branch hbv_9
      store_step with ih.eo__24get_5faci_5fnormal_5fform s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      store_step with ih.eo__24aci_5fnorm_5feq s4 v10 v5 _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v5 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 v10
      have h_ite_v16 := (show if_0_eo__24eo_5fprog_5faci_5fnorm s5 v11 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24eo_5fprog_5faci_5fnorm
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
        · ite_branch hbv_12
          store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_12 h_v12)
        · ite_branch hbv_12
          store_step with ih.eo__24get_5faci_5fnormal_5fform s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
          store_step with ih.eo__24get_5faci_5fnormal_5fform s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping
          store_step with ih.eo__24aci_5fnorm_5feq s7 v13 v14 _ _ hinv7 h64 (hG.rem hrem) h_v13 h_v14 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_v13 h_v14 v13 v14
          ite_done hinv8 hG with (eo_ite_false_rep _ hx_12 h_v15)
        · ite_branch hbv_12
          ite_stuck hinv5 hG with hx_12)
      store_step with h_ite_v16 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v16 h_v11 v11
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_9 h_v16)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v17 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v17 h_v8 hinv3 s3 v8
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_v2 h_v5 h_v17 dropping hinv4 s4
  have h_req_v22 := (show requires_2_eo__24eo_5fprog_5faci_5fnorm s5 v17 v18 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_2_eo__24eo_5fprog_5faci_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v17 v18 with h_v17 h_v18 using hinv5 hG
    req_stuck h_v17 as hq_v17 using hinv5 hG
    store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_v2 h_v5 dropping h_v17 h_v18 hinv5 s5 v17 v18
    store_step with Store.apply_rep s6 v19 v5 _ _ hinv6 h64 h_v19 h_v5 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_v2 dropping h_v19 h_v5 hinv6 s6 v19 v5
    store_step with Store.apply_rep s7 v20 v2 _ _ hinv7 h64 h_v20 h_v2 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying dropping h_v2 h_v20 hinv7 s7 v2 v20
    req_done hinv8 hG with h_v21 using hq_v17)
  store_step with h_req_v22 as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying dropping h_req_v22 h_v17 h_v18 h_v2 h_v5 hinv5 s5 v17 v18 v2 v5
  case_done hinv9 hG with h_v22 in EoCases.__eo_prog_aci_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_aci_norm`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5faci_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5faci_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_aci_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_aci_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5faci_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_aci_norm.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5faci_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_aci_norm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5faci_5fnorm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_aci_norm x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_aci_norm.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_aci_norm
  unfold EoCases.__eo_prog_aci_norm.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5faci_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5faci_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_aci_norm x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5faci_5fnorm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5faci_5fnorm
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5faci_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_aci_norm.case_0

theorem eo__24eo_5fprog_5faci_5fnorm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5faci_5fnorm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5faci_5fnorm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5faci_5fnorm s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_aci_norm x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5faci_5fnorm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5falpha_5fequiv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5falpha_5fequiv s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_alpha_equiv.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_alpha_equiv.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5falpha_5fequiv
  have hG := Store.Grows.refl s
  store_step with ih.eo__24is_5fvar_5flist s a1 _ hinv h64 hrem h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s2 e_v2 (by rw [he_v2]; rfl) h_v1 h_a1 hinv2 h64 (hG.rem hrem) (by not_left_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with Store.builtin_spec_eq s3 e_v3 (by rw [he_v3]; rfl) h_v2 h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v2 he_v3 hinv3 e_v3 s3 v2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_and s4 e_v4 (by rw [he_v4]; rfl) h_v0 h_v3 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v3 he_v4 hinv4 e_v4 s4 v0 v3
  store_step with ih.eo__24is_5fvar_5flist s5 a2 _ hinv5 h64 (hG.rem hrem) h_a2 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v5 dropping hinv6 s6
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s7 e_v7 (by rw [he_v7]; rfl) h_v6 h_a2 hinv7 h64 (hG.rem hrem) (by not_left_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v5 dropping h_v6 he_v7 hinv7 e_v7 s7 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s8 e_v8 (by rw [he_v8]; rfl) h_v7 h_a2 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v5 dropping h_v7 he_v8 hinv8 e_v8 s8 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_and s9 e_v9 (by rw [he_v9]; rfl) h_v5 h_v8 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v5 h_v8 he_v9 hinv9 e_v9 s9 v5 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_and s10 e_v10 (by rw [he_v10]; rfl) h_v4 h_v9 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v4 h_v9 he_v10 hinv10 e_v10 s10 v4 v9
  store_step with ih.eo__24is_5frenaming_5frec s11 a1 a2 _ _ hinv11 h64 (hG.rem hrem) h_a1 h_a2 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v10 dropping hinv11 s11
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_and s12 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v10 h_v11 he_v12 hinv12 e_v12 s12 v10 v11
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v12 dropping hinv13 s13
  have h_req_v28 := (show requires_2_eo__24eo_5fprog_5falpha_5fequiv s14 v12 v13 a0 a1 a2 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_2_eo__24eo_5fprog_5falpha_5fequiv
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s14
    req_same v12 v13 with h_v12 h_v13 using hinv14 hG
    req_stuck h_v12 as hq_v12 using hinv14 hG
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v12 h_v13 hinv14 s14 v12 v13
    store_step with ih.eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec s15 a0 a1 v14 _ _ _ hinv15 h64 (hG.rem hrem) h_a0 h_a1 h_v14 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v14 hinv15 s15 v14
    store_step with Store.literal_boolean_spec s16 false hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v15 dropping hinv16 s16
    have h_req_v27 := (show requires_1_eo__24eo_5fprog_5falpha_5fequiv s17 v15 v16 a0 a2 a1 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_1_eo__24eo_5fprog_5falpha_5fequiv
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s17
      req_same v15 v16 with h_v15 h_v16 using hinv17 hG
      req_stuck h_v15 as hq_v15 using hinv17 hG
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v15 h_v16 hinv17 s17 v15 v16
      store_step with ih.eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec s18 a0 a2 v17 _ _ _ hinv18 h64 (hG.rem hrem) h_a0 h_a2 h_v17 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v17 hinv18 s18 v17
      store_step with Store.literal_boolean_spec s19 false hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v18 dropping hinv19 s19
      have h_req_v26 := (show requires_0_eo__24eo_5fprog_5falpha_5fequiv s20 v18 v19 a0 a1 a2 ⦃ r s' => s'.Inv ∧ s20.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_0_eo__24eo_5fprog_5falpha_5fequiv
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s20
        req_same v18 v19 with h_v18 h_v19 using hinv20 hG
        req_stuck h_v18 as hq_v18 using hinv20 hG
        store_step with CtorSpec.eo__3d.constant s20 hinv20 h64 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v18 h_v19 hinv20 s20 v18 v19
        store_step with Store.apply_rep s21 v20 a0 _ _ hinv21 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v20 hinv21 s21 v20
        store_step with Store.literal_boolean_spec s22 true hinv22 h64 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv22 s22
        store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s23 hinv23 h64 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v22 dropping hinv23 s23
        store_step with ih.eo__24substitute_5fsimul_5frec s24 v22 a0 a1 a2 v23 _ _ _ _ _ hinv24 h64 (hG.rem hrem) h_v22 h_a0 h_a1 h_a2 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v21 dropping h_a0 h_a1 h_a2 h_v22 h_v23 hinv24 s24 v22 v23
        store_step with Store.apply_mk_rep s25 v21 v24 _ _ hinv25 h64 h_v21 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying dropping h_v21 h_v24 hinv25 s25 v21 v24
        req_done hinv26 hG with h_v25 using hq_v18)
      store_step with h_req_v26 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying dropping h_a0 h_a1 h_a2 h_req_v26 h_v18 h_v19 hinv20 s20 v18 v19
      req_done hinv27 hG with h_v26 using hq_v15)
    store_step with h_req_v27 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying dropping h_a0 h_a1 h_a2 h_req_v27 h_v15 h_v16 hinv17 s17 v15 v16
    req_done hinv28 hG with h_v27 using hq_v12)
  store_step with h_req_v28 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying dropping h_a1 h_a2 h_req_v28 h_v12 h_v13 hinv14 s14 v12 v13
  case_done hinv29 hG with h_v28 in EoCases.__eo_prog_alpha_equiv.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_alpha_equiv` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5falpha_5fequiv.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_alpha_equiv x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_alpha_equiv.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_alpha_equiv
  unfold EoCases.__eo_prog_alpha_equiv.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5falpha_5fequiv_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5falpha_5fequiv s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_alpha_equiv x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5falpha_5fequiv.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5falpha_5fequiv
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5falpha_5fequiv_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_alpha_equiv.case_0

theorem eo__24eo_5fprog_5falpha_5fequiv_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5falpha_5fequiv.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5falpha_5fequiv
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5falpha_5fequiv s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_alpha_equiv x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5falpha_5fequiv_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fand_5felim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fand_5felim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_and_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_and_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fand_5felim
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_and_elim.case_0
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying h_a0 h_v1 dropping h_a1
  step as ⟨e_v3, he_v3⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s1 e_v3 (by rw [he_v3]; rfl) h_v2 h_v1 h_a0 hinv1 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 he_v3 hinv1 e_v3 s1 v1 v2
  case_done hinv2 hG with h_v3 in EoCases.__eo_prog_and_elim.case_0 using hn_a0

/-- Case 0 of `$eo_prog_and_elim`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fand_5felim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fand_5felim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_and_elim.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_and_elim.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fand_5felim s a0 a1 = case_0_eo__24eo_5fprog_5fand_5felim s a0 a1 from by
    unfold try_0_eo__24eo_5fprog_5fand_5felim case_0_eo__24eo_5fprog_5fand_5felim
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fand_5felim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0

/-- logos's `__eo_prog_and_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fand_5felim.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_and_elim x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_and_elim.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_and_elim
  unfold EoCases.__eo_prog_and_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fand_5felim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fand_5felim s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_and_elim x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fand_5felim.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fand_5felim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fand_5felim_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_and_elim.case_0

theorem eo__24eo_5fprog_5fand_5felim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fand_5felim.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fand_5felim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fand_5felim s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_and_elim x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fand_5felim_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fand_5fintro_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5fprog_5fand_5fintro s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_and_intro.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_and_intro.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fand_5fintro
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_and_intro.case_0
  case_done hinv hG with h_v1 in EoCases.__eo_prog_and_intro.case_0 using

/-- Case 0 of `$eo_prog_and_intro`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fand_5fintro_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_0_eo__24eo_5fprog_5fand_5fintro s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_and_intro.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_and_intro.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fand_5fintro s a0 = case_0_eo__24eo_5fprog_5fand_5fintro s a0 from by
    unfold try_0_eo__24eo_5fprog_5fand_5fintro case_0_eo__24eo_5fprog_5fand_5fintro
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fand_5fintro_spec n ih s a0 x_a0 hinv h64 hrem h_a0

/-- logos's `__eo_prog_and_intro` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fand_5fintro.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_and_intro x_a0 =
      (firstSome [EoCases.__eo_prog_and_intro.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_and_intro
  unfold EoCases.__eo_prog_and_intro.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fand_5fintro_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fand_5fintro s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_and_intro x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fand_5fintro.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fand_5fintro
  have hG := Store.Grows.refl s
  case_step with try_0_eo__24eo_5fprog_5fand_5fintro_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_prog_and_intro.case_0

theorem eo__24eo_5fprog_5fand_5fintro_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fand_5fintro.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fand_5fintro
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fand_5fintro s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_and_intro x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fand_5fintro_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dabs_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dabs_2deq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_abs_eq.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_abs_eq.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dabs_2deq
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_abs.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with CtorSpec.eo_abs.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v4 v6 _ _ hinv7 h64 h_v4 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v4 h_v6 hinv7 s7 v4 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v8 dropping hinv9 s9
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a0 _ _ hinv11 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v11 a1 _ _ hinv12 h64 h_v11 h_a1 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v9 v12 _ _ hinv13 h64 h_v9 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v8 dropping h_v12 h_v9 hinv13 s13 v12 v9
  store_step with CtorSpec.eo_or.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v8 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo__3d.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v8 h_v13 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v15 a0 _ _ hinv16 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a1 h_v8 h_v13 h_v14 dropping h_a0 h_v15 hinv16 s16 v15
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a1 h_v8 h_v13 h_v14 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a1 _ _ hinv18 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v8 h_v13 h_v14 h_v16 dropping h_a1 h_v17 hinv18 s18 v17
  store_step with Store.apply_rep s19 v16 v18 _ _ hinv19 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v8 h_v13 h_v14 dropping h_v16 h_v18 hinv19 s19 v16 v18
  store_step with Store.apply_rep s20 v14 v19 _ _ hinv20 h64 h_v14 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v8 h_v13 dropping h_v14 h_v19 hinv20 s20 v14 v19
  store_step with Store.literal_boolean_spec s21 false hinv21 h64 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v8 h_v13 h_v20 dropping hinv21 s21
  store_step with Store.apply_rep s22 v20 v21 _ _ hinv22 h64 h_v20 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v8 h_v13 dropping h_v20 h_v21 hinv22 s22 v20 v21
  store_step with Store.apply_rep s23 v13 v22 _ _ hinv23 h64 h_v13 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v8 dropping h_v13 h_v22 hinv23 s23 v13 v22
  store_step with Store.apply_rep s24 v8 v23 _ _ hinv24 h64 h_v8 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying dropping h_v23 h_v8 hinv24 s24 v23 v8
  case_done hinv25 hG with h_v24 in EoCases.__eo_prog_arith_abs_eq.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_abs_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dabs_2deq.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_abs_eq x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_abs_eq.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_abs_eq
  unfold EoCases.__eo_prog_arith_abs_eq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dabs_2deq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dabs_2deq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_abs_eq x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dabs_2deq.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dabs_2deq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dabs_2deq_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_abs_eq.case_0

theorem eo__24eo_5fprog_5farith_2dabs_2deq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dabs_2deq.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dabs_2deq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dabs_2deq s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_abs_eq x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dabs_2deq_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_abs_int_gt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_abs_int_gt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_abs.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with CtorSpec.eo_abs.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v4 v6 _ _ hinv7 h64 h_v4 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v4 h_v6 hinv7 s7 v4 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with CtorSpec.eo_ite.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v8 dropping hinv9 s9
  store_step with CtorSpec.eo__3e_3d.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a0 _ _ hinv11 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping h_v10 hinv11 s11 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v9 v13 _ _ hinv14 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v8 dropping h_v13 h_v9 hinv14 s14 v13 v9
  store_step with CtorSpec.eo_ite.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo__3e_3d.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v15 dropping hinv16 s16
  store_step with Store.apply_rep s17 v16 a1 _ _ hinv17 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v15 dropping h_v16 hinv17 s17 v16
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by rfl) hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v15 h_v17 dropping hinv18 s18
  store_step with Store.apply_rep s19 v17 v18 _ _ hinv19 h64 h_v17 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v15 dropping h_v17 h_v18 hinv19 s19 v17 v18
  store_step with Store.apply_rep s20 v15 v19 _ _ hinv20 h64 h_v15 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 dropping h_v15 h_v19 hinv20 s20 v15 v19
  store_step with CtorSpec.eo__3e.constant s21 hinv21 h64 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v20 dropping hinv21 s21
  store_step with Store.apply_rep s22 v21 a0 _ _ hinv22 h64 h_v21 h_a0 (by ns_tac) (by ns_tac) as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v20 dropping h_v21 hinv22 s22 v21
  store_step with Store.apply_rep s23 v22 a1 _ _ hinv23 h64 h_v22 h_a1 (by ns_tac) (by ns_tac) as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v20 dropping h_v22 hinv23 s23 v22
  store_step with Store.apply_rep s24 v20 v23 _ _ hinv24 h64 h_v20 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 dropping h_v20 h_v23 hinv24 s24 v20 v23
  store_step with CtorSpec.eo__3e.constant s25 hinv25 h64 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v24 dropping hinv25 s25
  store_step with Store.apply_rep s26 v25 a0 _ _ hinv26 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v24 dropping h_v25 hinv26 s26 v25
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s27 hinv27 h64 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v24 h_v26 dropping hinv27 s27
  store_step with Store.apply_rep s28 v27 a1 _ _ hinv28 h64 h_v27 h_a1 (by ns_tac) (by ns_tac) as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v24 h_v26 dropping h_v27 hinv28 s28 v27
  store_step with Store.apply_rep s29 v26 v28 _ _ hinv29 h64 h_v26 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 h_v24 dropping h_v26 h_v28 hinv29 s29 v26 v28
  store_step with Store.apply_rep s30 v24 v29 _ _ hinv30 h64 h_v24 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s31, hinv31, h_v30⟩ growing hG carrying h_a0 h_a1 h_v8 h_v14 dropping h_v24 h_v29 hinv30 s30 v24 v29
  store_step with Store.apply_rep s31 v14 v30 _ _ hinv31 h64 h_v14 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s32, hinv32, h_v31⟩ growing hG carrying h_a0 h_a1 h_v8 dropping h_v14 h_v30 hinv31 s31 v14 v30
  store_step with CtorSpec.eo_ite.constant s32 hinv32 h64 as ⟨v32, s33, hinv33, h_v32⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 dropping hinv32 s32
  store_step with CtorSpec.eo__3e_3d.constant s33 hinv33 h64 as ⟨v33, s34, hinv34, h_v33⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v32 dropping hinv33 s33
  store_step with Store.apply_rep s34 v33 a1 _ _ hinv34 h64 h_v33 h_a1 (by ns_tac) (by ns_tac) as ⟨v34, s35, hinv35, h_v34⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v32 dropping h_v33 hinv34 s34 v33
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s35 0#u32 (0) (by rfl) hinv35 h64 as ⟨v35, s36, hinv36, h_v35⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v32 h_v34 dropping hinv35 s35
  store_step with Store.apply_rep s36 v34 v35 _ _ hinv36 h64 h_v34 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s37, hinv37, h_v36⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v32 dropping h_v34 h_v35 hinv36 s36 v34 v35
  store_step with Store.apply_rep s37 v32 v36 _ _ hinv37 h64 h_v32 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s38, hinv38, h_v37⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 dropping h_v32 h_v36 hinv37 s37 v32 v36
  store_step with CtorSpec.eo__3e.constant s38 hinv38 h64 as ⟨v38, s39, hinv39, h_v38⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v37 dropping hinv38 s38
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s39 hinv39 h64 as ⟨v39, s40, hinv40, h_v39⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v37 h_v38 dropping hinv39 s39
  store_step with Store.apply_rep s40 v39 a0 _ _ hinv40 h64 h_v39 h_a0 (by ns_tac) (by ns_tac) as ⟨v40, s41, hinv41, h_v40⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v37 h_v38 dropping h_v39 hinv40 s40 v39
  store_step with Store.apply_rep s41 v38 v40 _ _ hinv41 h64 h_v38 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s42, hinv42, h_v41⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v37 dropping h_v38 h_v40 hinv41 s41 v38 v40
  store_step with Store.apply_rep s42 v41 a1 _ _ hinv42 h64 h_v41 h_a1 (by ns_tac) (by ns_tac) as ⟨v42, s43, hinv43, h_v42⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v37 dropping h_v41 hinv42 s42 v41
  store_step with Store.apply_rep s43 v37 v42 _ _ hinv43 h64 h_v37 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s44, hinv44, h_v43⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 dropping h_v37 h_v42 hinv43 s43 v37 v42
  store_step with CtorSpec.eo__3e.constant s44 hinv44 h64 as ⟨v44, s45, hinv45, h_v44⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v43 dropping hinv44 s44
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s45 hinv45 h64 as ⟨v45, s46, hinv46, h_v45⟩ growing hG carrying h_a0 h_a1 h_v8 h_v31 h_v43 h_v44 dropping hinv45 s45
  store_step with Store.apply_rep s46 v45 a0 _ _ hinv46 h64 h_v45 h_a0 (by ns_tac) (by ns_tac) as ⟨v46, s47, hinv47, h_v46⟩ growing hG carrying h_a1 h_v8 h_v31 h_v43 h_v44 dropping h_a0 h_v45 hinv46 s46 v45
  store_step with Store.apply_rep s47 v44 v46 _ _ hinv47 h64 h_v44 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s48, hinv48, h_v47⟩ growing hG carrying h_a1 h_v8 h_v31 h_v43 dropping h_v44 h_v46 hinv47 s47 v44 v46
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s48 hinv48 h64 as ⟨v48, s49, hinv49, h_v48⟩ growing hG carrying h_a1 h_v8 h_v31 h_v43 h_v47 dropping hinv48 s48
  store_step with Store.apply_rep s49 v48 a1 _ _ hinv49 h64 h_v48 h_a1 (by ns_tac) (by ns_tac) as ⟨v49, s50, hinv50, h_v49⟩ growing hG carrying h_v8 h_v31 h_v43 h_v47 dropping h_a1 h_v48 hinv49 s49 v48
  store_step with Store.apply_rep s50 v47 v49 _ _ hinv50 h64 h_v47 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s51, hinv51, h_v50⟩ growing hG carrying h_v8 h_v31 h_v43 dropping h_v47 h_v49 hinv50 s50 v47 v49
  store_step with Store.apply_rep s51 v43 v50 _ _ hinv51 h64 h_v43 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s52, hinv52, h_v51⟩ growing hG carrying h_v8 h_v31 dropping h_v43 h_v50 hinv51 s51 v43 v50
  store_step with Store.apply_rep s52 v31 v51 _ _ hinv52 h64 h_v31 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s53, hinv53, h_v52⟩ growing hG carrying h_v8 dropping h_v31 h_v51 hinv52 s52 v31 v51
  store_step with Store.apply_rep s53 v8 v52 _ _ hinv53 h64 h_v8 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s54, hinv54, h_v53⟩ growing hG carrying dropping h_v52 h_v8 hinv53 s53 v52 v8
  case_done hinv54 hG with h_v53 in EoCases.__eo_prog_arith_abs_int_gt.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_abs_int_gt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dabs_2dint_2dgt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_abs_int_gt x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_abs_int_gt.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_abs_int_gt
  unfold EoCases.__eo_prog_arith_abs_int_gt.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_abs_int_gt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dabs_2dint_2dgt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_abs_int_gt.case_0

theorem eo__24eo_5fprog_5farith_2dabs_2dint_2dgt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dabs_2dint_2dgt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dabs_2dint_2dgt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_abs_int_gt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dabs_2dint_2dgt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_abs_real_gt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_abs_real_gt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_abs.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with CtorSpec.eo_abs.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v4 v6 _ _ hinv7 h64 h_v4 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v4 h_v6 hinv7 s7 v4 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with CtorSpec.eo_ite.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v8 dropping hinv9 s9
  store_step with CtorSpec.eo__3e_3d.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a0 _ _ hinv11 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping h_v10 hinv11 s11 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s12 _ hinv12 h64 as ⟨v13, s13, hinv13, h_v13⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 h_v11 dropping hinv12 s12
  replace h_v13 := Represents.rep_of_eq h_v13 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s13 v11 v13 _ _ hinv13 h64 h_v11 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s14, hinv14, h_v14⟩ growing hG carrying h_a0 h_a1 h_v8 h_v9 dropping h_v11 h_v13 hinv13 s13 v11 v13
  store_step with Store.apply_rep s14 v9 v14 _ _ hinv14 h64 h_v9 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s15, hinv15, h_v15⟩ growing hG carrying h_a0 h_a1 h_v8 dropping h_v14 h_v9 hinv14 s14 v14 v9
  store_step with CtorSpec.eo_ite.constant s15 hinv15 h64 as ⟨v16, s16, hinv16, h_v16⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 dropping hinv15 s15
  store_step with CtorSpec.eo__3e_3d.constant s16 hinv16 h64 as ⟨v17, s17, hinv17, h_v17⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v16 dropping hinv16 s16
  store_step with Store.apply_rep s17 v17 a1 _ _ hinv17 h64 h_v17 h_a1 (by ns_tac) (by ns_tac) as ⟨v18, s18, hinv18, h_v18⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v16 dropping h_v17 hinv17 s17 v17
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s18 _ hinv18 h64 as ⟨v20, s19, hinv19, h_v20⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v16 h_v18 dropping hinv18 s18
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s19 v18 v20 _ _ hinv19 h64 h_v18 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s20, hinv20, h_v21⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v16 dropping h_v18 h_v20 hinv19 s19 v18 v20
  store_step with Store.apply_rep s20 v16 v21 _ _ hinv20 h64 h_v16 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s21, hinv21, h_v22⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 dropping h_v16 h_v21 hinv20 s20 v16 v21
  store_step with CtorSpec.eo__3e.constant s21 hinv21 h64 as ⟨v23, s22, hinv22, h_v23⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v22 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 a0 _ _ hinv22 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s23, hinv23, h_v24⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v22 dropping h_v23 hinv22 s22 v23
  store_step with Store.apply_rep s23 v24 a1 _ _ hinv23 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s24, hinv24, h_v25⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v22 dropping h_v24 hinv23 s23 v24
  store_step with Store.apply_rep s24 v22 v25 _ _ hinv24 h64 h_v22 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s25, hinv25, h_v26⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 dropping h_v22 h_v25 hinv24 s24 v22 v25
  store_step with CtorSpec.eo__3e.constant s25 hinv25 h64 as ⟨v27, s26, hinv26, h_v27⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v26 dropping hinv25 s25
  store_step with Store.apply_rep s26 v27 a0 _ _ hinv26 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s27, hinv27, h_v28⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v26 dropping h_v27 hinv26 s26 v27
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s27 hinv27 h64 as ⟨v29, s28, hinv28, h_v29⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v26 h_v28 dropping hinv27 s27
  store_step with Store.apply_rep s28 v29 a1 _ _ hinv28 h64 h_v29 h_a1 (by ns_tac) (by ns_tac) as ⟨v30, s29, hinv29, h_v30⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v26 h_v28 dropping h_v29 hinv28 s28 v29
  store_step with Store.apply_rep s29 v28 v30 _ _ hinv29 h64 h_v28 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s30, hinv30, h_v31⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 h_v26 dropping h_v28 h_v30 hinv29 s29 v28 v30
  store_step with Store.apply_rep s30 v26 v31 _ _ hinv30 h64 h_v26 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s31, hinv31, h_v32⟩ growing hG carrying h_a0 h_a1 h_v8 h_v15 dropping h_v26 h_v31 hinv30 s30 v26 v31
  store_step with Store.apply_rep s31 v15 v32 _ _ hinv31 h64 h_v15 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s32, hinv32, h_v33⟩ growing hG carrying h_a0 h_a1 h_v8 dropping h_v15 h_v32 hinv31 s31 v15 v32
  store_step with CtorSpec.eo_ite.constant s32 hinv32 h64 as ⟨v34, s33, hinv33, h_v34⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 dropping hinv32 s32
  store_step with CtorSpec.eo__3e_3d.constant s33 hinv33 h64 as ⟨v35, s34, hinv34, h_v35⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v34 dropping hinv33 s33
  store_step with Store.apply_rep s34 v35 a1 _ _ hinv34 h64 h_v35 h_a1 (by ns_tac) (by ns_tac) as ⟨v36, s35, hinv35, h_v36⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v34 dropping h_v35 hinv34 s34 v35
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s35 _ hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v34 h_v36 dropping hinv35 s35
  replace h_v38 := Represents.rep_of_eq h_v38 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s36 v36 v38 _ _ hinv36 h64 h_v36 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v34 dropping h_v36 h_v38 hinv36 s36 v36 v38
  store_step with Store.apply_rep s37 v34 v39 _ _ hinv37 h64 h_v34 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 dropping h_v34 h_v39 hinv37 s37 v34 v39
  store_step with CtorSpec.eo__3e.constant s38 hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v40 dropping hinv38 s38
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v40 h_v41 dropping hinv39 s39
  store_step with Store.apply_rep s40 v42 a0 _ _ hinv40 h64 h_v42 h_a0 (by ns_tac) (by ns_tac) as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v40 h_v41 dropping h_v42 hinv40 s40 v42
  store_step with Store.apply_rep s41 v41 v43 _ _ hinv41 h64 h_v41 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v40 dropping h_v41 h_v43 hinv41 s41 v41 v43
  store_step with Store.apply_rep s42 v44 a1 _ _ hinv42 h64 h_v44 h_a1 (by ns_tac) (by ns_tac) as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v40 dropping h_v44 hinv42 s42 v44
  store_step with Store.apply_rep s43 v40 v45 _ _ hinv43 h64 h_v40 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 dropping h_v40 h_v45 hinv43 s43 v40 v45
  store_step with CtorSpec.eo__3e.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v46 dropping hinv44 s44
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s45 hinv45 h64 as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_a0 h_a1 h_v8 h_v33 h_v46 h_v47 dropping hinv45 s45
  store_step with Store.apply_rep s46 v48 a0 _ _ hinv46 h64 h_v48 h_a0 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_a1 h_v8 h_v33 h_v46 h_v47 dropping h_a0 h_v48 hinv46 s46 v48
  store_step with Store.apply_rep s47 v47 v49 _ _ hinv47 h64 h_v47 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_a1 h_v8 h_v33 h_v46 dropping h_v47 h_v49 hinv47 s47 v47 v49
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s48 hinv48 h64 as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_a1 h_v8 h_v33 h_v46 h_v50 dropping hinv48 s48
  store_step with Store.apply_rep s49 v51 a1 _ _ hinv49 h64 h_v51 h_a1 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v8 h_v33 h_v46 h_v50 dropping h_a1 h_v51 hinv49 s49 v51
  store_step with Store.apply_rep s50 v50 v52 _ _ hinv50 h64 h_v50 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v8 h_v33 h_v46 dropping h_v50 h_v52 hinv50 s50 v50 v52
  store_step with Store.apply_rep s51 v46 v53 _ _ hinv51 h64 h_v46 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v8 h_v33 dropping h_v46 h_v53 hinv51 s51 v46 v53
  store_step with Store.apply_rep s52 v33 v54 _ _ hinv52 h64 h_v33 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v8 dropping h_v33 h_v54 hinv52 s52 v33 v54
  store_step with Store.apply_rep s53 v8 v55 _ _ hinv53 h64 h_v8 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying dropping h_v55 h_v8 hinv53 s53 v55 v8
  case_done hinv54 hG with h_v56 in EoCases.__eo_prog_arith_abs_real_gt.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_abs_real_gt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_abs_real_gt x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_abs_real_gt.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_abs_real_gt
  unfold EoCases.__eo_prog_arith_abs_real_gt.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_abs_real_gt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_abs_real_gt.case_0

theorem eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_abs_real_gt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_div_int_to_real.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_div_int_to_real.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__2f.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__2f.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_to_5freal.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with CtorSpec.eo_to_5freal.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v4 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v8 dropping h_a1 h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v8 v10 _ _ hinv11 h64 h_v8 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 dropping h_v10 h_v8 hinv11 s11 v10 v8
  store_step with Store.apply_rep s12 v4 v11 _ _ hinv12 h64 h_v4 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v4 hinv12 s12 v11 v4
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_arith_div_int_to_real.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_div_int_to_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_div_int_to_real x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_div_int_to_real.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_div_int_to_real
  unfold EoCases.__eo_prog_arith_div_int_to_real.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_div_int_to_real x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_div_int_to_real.case_0

theorem eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_div_int_to_real x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_div_total_int_to_real.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_div_total_int_to_real.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__2f_5ftotal.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__2f_5ftotal.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_to_5freal.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with CtorSpec.eo_to_5freal.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v4 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v8 dropping h_a1 h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v8 v10 _ _ hinv11 h64 h_v8 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 dropping h_v10 h_v8 hinv11 s11 v10 v8
  store_step with Store.apply_rep s12 v4 v11 _ _ hinv12 h64 h_v4 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v4 hinv12 s12 v11 v4
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_arith_div_total_int_to_real.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_div_total_int_to_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_div_total_int_to_real x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_div_total_int_to_real.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_div_total_int_to_real
  unfold EoCases.__eo_prog_arith_div_total_int_to_real.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_div_total_int_to_real x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_div_total_int_to_real.case_0

theorem eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_div_total_int_to_real x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_div_total_zero_int.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_div_total_zero_int.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__2f_5ftotal.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v0 h_v4 hinv5 s5 v0 v4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s6 _ hinv6 h64 as ⟨v7, s7, hinv7, h_v7⟩ growing hG carrying h_v5 dropping hinv6 s6
  replace h_v7 := Represents.rep_of_eq h_v7 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s7 v5 v7 _ _ hinv7 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s8, hinv8, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv7 s7 v5 v7
  case_done hinv8 hG with h_v8 in EoCases.__eo_prog_arith_div_total_zero_int.case_0 using hn_a0

/-- logos's `__eo_prog_arith_div_total_zero_int` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_arith_div_total_zero_int x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_div_total_zero_int.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_div_total_zero_int
  unfold EoCases.__eo_prog_arith_div_total_zero_int.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_div_total_zero_int x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_arith_div_total_zero_int.case_0

theorem eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_arith_div_total_zero_int x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_div_total_zero_real.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_div_total_zero_real.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo__2f_5ftotal.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s3 _ hinv3 h64 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying h_v0 h_v2 dropping hinv3 s3
  replace h_v4 := Represents.rep_of_eq h_v4 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s4 v2 v4 _ _ hinv4 h64 h_v2 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying h_v0 dropping h_v2 h_v4 hinv4 s4 v2 v4
  store_step with Store.apply_rep s5 v0 v5 _ _ hinv5 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s6, hinv6, h_v6⟩ growing hG carrying dropping h_v0 h_v5 hinv5 s5 v0 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s6 _ hinv6 h64 as ⟨v8, s7, hinv7, h_v8⟩ growing hG carrying h_v6 dropping hinv6 s6
  replace h_v8 := Represents.rep_of_eq h_v8 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s7 v6 v8 _ _ hinv7 h64 h_v6 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s8, hinv8, h_v9⟩ growing hG carrying dropping h_v6 h_v8 hinv7 s7 v6 v8
  case_done hinv8 hG with h_v9 in EoCases.__eo_prog_arith_div_total_zero_real.case_0 using hn_a0

/-- logos's `__eo_prog_arith_div_total_zero_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_arith_div_total_zero_real x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_div_total_zero_real.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_div_total_zero_real
  unfold EoCases.__eo_prog_arith_div_total_zero_real.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_div_total_zero_real x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_arith_div_total_zero_real.case_0

theorem eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_arith_div_total_zero_real x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2ddivisible_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2ddivisible_2delim s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_divisible_elim.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_divisible_elim.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2ddivisible_2delim
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  pat_same v14 a0 with h_v14 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_arith_divisible_elim.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v17 h_v4 hinv4 s4 v17 v4
  store_step with CtorSpec.eo_divisible.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a1 h_v18 dropping h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v18 v21 _ _ hinv8 h64 h_v18 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_a1 dropping h_v18 h_v21 hinv8 s8 v18 v21
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_a1 h_v22 dropping hinv9 s9
  store_step with CtorSpec.eo_mod_5ftotal.constant s10 hinv10 h64 as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a0 h_a1 h_v22 h_v23 dropping hinv10 s10
  store_step with Store.apply_rep s11 v24 a1 _ _ hinv11 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a0 h_v22 h_v23 dropping h_a1 h_v24 hinv11 s11 v24
  store_step with Store.apply_rep s12 v25 a0 _ _ hinv12 h64 h_v25 h_a0 (by ns_tac) (by ns_tac) as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_v22 h_v23 dropping h_a0 h_v25 hinv12 s12 v25
  store_step with Store.apply_rep s13 v23 v26 _ _ hinv13 h64 h_v23 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying h_v22 dropping h_v23 h_v26 hinv13 s13 v23 v26
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v28, s15, hinv15, h_v28⟩ growing hG carrying h_v22 h_v27 dropping hinv14 s14
  store_step with Store.apply_rep s15 v27 v28 _ _ hinv15 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying h_v22 dropping h_v27 h_v28 hinv15 s15 v27 v28
  store_step with Store.apply_rep s16 v22 v29 _ _ hinv16 h64 h_v22 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s17, hinv17, h_v30⟩ growing hG carrying dropping h_v22 h_v29 hinv16 s16 v22 v29
  case_done hinv17 hG with h_v30 in EoCases.__eo_prog_arith_divisible_elim.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- Case 0 of `$eo_prog_arith-divisible-elim`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5farith_2ddivisible_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5farith_2ddivisible_2delim s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_divisible_elim.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_divisible_elim.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5farith_2ddivisible_2delim s a0 a1 a2 = case_0_eo__24eo_5fprog_5farith_2ddivisible_2delim s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5farith_2ddivisible_2delim case_0_eo__24eo_5fprog_5farith_2ddivisible_2delim
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5farith_2ddivisible_2delim_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_arith_divisible_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2ddivisible_2delim.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_arith_divisible_elim x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_divisible_elim.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_divisible_elim
  unfold EoCases.__eo_prog_arith_divisible_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2ddivisible_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5farith_2ddivisible_2delim s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_divisible_elim x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2ddivisible_2delim.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5farith_2ddivisible_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5farith_2ddivisible_2delim_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_divisible_elim.case_0

theorem eo__24eo_5fprog_5farith_2ddivisible_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2ddivisible_2delim.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5farith_2ddivisible_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2ddivisible_2delim s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_arith_divisible_elim x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2ddivisible_2delim_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2delim_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2delim_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_elim_gt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_elim_gt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2delim_2dgt
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_not.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__3e_3d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a1 _ _ hinv7 h64 h_v6 h_a1 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v4 h_v5 dropping h_a1 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  store_step with Store.apply_rep s10 v4 v9 _ _ hinv10 h64 h_v4 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v4 h_v9 hinv10 s10 v4 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_arith_elim_gt.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_elim_gt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2delim_2dgt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_elim_gt x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_elim_gt.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_elim_gt
  unfold EoCases.__eo_prog_arith_elim_gt.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2delim_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2delim_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_elim_gt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2delim_2dgt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2delim_2dgt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2delim_2dgt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_elim_gt.case_0

theorem eo__24eo_5fprog_5farith_2delim_2dgt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2delim_2dgt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2delim_2dgt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2delim_2dgt s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_elim_gt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2delim_2dgt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_elim_int_gt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_elim_int_gt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dgt
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a1 h_v4 dropping h_a0 h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo__2b.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v6 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with CtorSpec.eo__2b.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 h_v6 h_v8 dropping hinv9 s9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by rfl) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v6 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 h_v6 h_v8 dropping h_v10 h_v9 hinv11 s11 v10 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v4 h_v6 h_v8 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v6 h_v8 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v8 v13 _ _ hinv14 h64 h_v8 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 h_v6 dropping h_v13 h_v8 hinv14 s14 v13 v8
  store_step with Store.apply_rep s15 v6 v14 _ _ hinv15 h64 h_v6 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 dropping h_v14 h_v6 hinv15 s15 v14 v6
  store_step with Store.apply_rep s16 v4 v15 _ _ hinv16 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v4 hinv16 s16 v15 v4
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_arith_elim_int_gt.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_elim_int_gt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2delim_2dint_2dgt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_elim_int_gt x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_elim_int_gt.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_elim_int_gt
  unfold EoCases.__eo_prog_arith_elim_int_gt.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2delim_2dint_2dgt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2delim_2dint_2dgt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_elim_int_gt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2delim_2dint_2dgt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2delim_2dint_2dgt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dgt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_elim_int_gt.case_0

theorem eo__24eo_5fprog_5farith_2delim_2dint_2dgt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2delim_2dint_2dgt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2delim_2dint_2dgt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2delim_2dint_2dgt s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_elim_int_gt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2delim_2dint_2dgt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dlt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dlt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_elim_int_lt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_elim_int_lt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dlt
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo__2b.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v4 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v6 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with CtorSpec.eo__2b.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 h_v6 h_v8 dropping hinv9 s9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by rfl) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v6 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 h_v6 h_v8 dropping h_v10 h_v9 hinv11 s11 v10 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v4 h_v6 h_v8 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v6 h_v8 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v8 v13 _ _ hinv14 h64 h_v8 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 h_v6 dropping h_v13 h_v8 hinv14 s14 v13 v8
  store_step with Store.apply_rep s15 v6 v14 _ _ hinv15 h64 h_v6 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 dropping h_v14 h_v6 hinv15 s15 v14 v6
  store_step with Store.apply_rep s16 v4 v15 _ _ hinv16 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v4 hinv16 s16 v15 v4
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_arith_elim_int_lt.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_elim_int_lt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2delim_2dint_2dlt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_elim_int_lt x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_elim_int_lt.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_elim_int_lt
  unfold EoCases.__eo_prog_arith_elim_int_lt.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2delim_2dint_2dlt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2delim_2dint_2dlt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_elim_int_lt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2delim_2dint_2dlt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2delim_2dint_2dlt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2delim_2dint_2dlt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_elim_int_lt.case_0

theorem eo__24eo_5fprog_5farith_2delim_2dint_2dlt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2delim_2dint_2dlt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2delim_2dint_2dlt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2delim_2dint_2dlt s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_elim_int_lt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2delim_2dint_2dlt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2delim_2dleq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2delim_2dleq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_elim_leq.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_elim_leq.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2delim_2dleq
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3c_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v4 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v4 h_v7 hinv8 s8 v4 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_arith_elim_leq.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_elim_leq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2delim_2dleq.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_elim_leq x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_elim_leq.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_elim_leq
  unfold EoCases.__eo_prog_arith_elim_leq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2delim_2dleq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2delim_2dleq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_elim_leq x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2delim_2dleq.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2delim_2dleq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2delim_2dleq_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_elim_leq.case_0

theorem eo__24eo_5fprog_5farith_2delim_2dleq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2delim_2dleq.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2delim_2dleq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2delim_2dleq s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_elim_leq x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2delim_2dleq_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2delim_2dlt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2delim_2dlt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_elim_lt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_elim_lt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2delim_2dlt
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_not.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__3e_3d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v5 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  store_step with Store.apply_rep s10 v4 v9 _ _ hinv10 h64 h_v4 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v4 h_v9 hinv10 s10 v4 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_arith_elim_lt.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_elim_lt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2delim_2dlt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_elim_lt x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_elim_lt.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_elim_lt
  unfold EoCases.__eo_prog_arith_elim_lt.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2delim_2dlt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2delim_2dlt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_elim_lt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2delim_2dlt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2delim_2dlt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2delim_2dlt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_elim_lt.case_0

theorem eo__24eo_5fprog_5farith_2delim_2dlt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2delim_2dlt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2delim_2dlt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2delim_2dlt s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_elim_lt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2delim_2dlt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dint s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_eq_elim_int.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_eq_elim_int.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dint
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_and.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__3e_3d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  store_step with CtorSpec.eo_and.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo__3c_3d.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v4 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_v4 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v12 a1 _ _ hinv13 h64 h_v12 h_a1 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v9 h_v10 dropping h_a1 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v10 v13 _ _ hinv14 h64 h_v10 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 h_v9 dropping h_v10 h_v13 hinv14 s14 v10 v13
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 h_v9 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v14 v15 _ _ hinv16 h64 h_v14 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v4 h_v9 dropping h_v14 h_v15 hinv16 s16 v14 v15
  store_step with Store.apply_rep s17 v9 v16 _ _ hinv17 h64 h_v9 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v4 dropping h_v16 h_v9 hinv17 s17 v16 v9
  store_step with Store.apply_rep s18 v4 v17 _ _ hinv18 h64 h_v4 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying dropping h_v17 h_v4 hinv18 s18 v17 v4
  case_done hinv19 hG with h_v18 in EoCases.__eo_prog_arith_eq_elim_int.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_eq_elim_int` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2deq_2delim_2dint.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_eq_elim_int x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_eq_elim_int.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_eq_elim_int
  unfold EoCases.__eo_prog_arith_eq_elim_int.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2deq_2delim_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2deq_2delim_2dint s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_eq_elim_int x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2deq_2delim_2dint.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2deq_2delim_2dint
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dint_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_eq_elim_int.case_0

theorem eo__24eo_5fprog_5farith_2deq_2delim_2dint_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2deq_2delim_2dint.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2deq_2delim_2dint
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2deq_2delim_2dint s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_eq_elim_int x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2deq_2delim_2dint_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_eq_elim_real.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_eq_elim_real.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dreal
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_and.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__3e_3d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  store_step with CtorSpec.eo_and.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 h_v9 dropping hinv10 s10
  store_step with CtorSpec.eo__3c_3d.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v4 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a0 _ _ hinv12 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_v4 h_v9 h_v10 dropping h_a0 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v12 a1 _ _ hinv13 h64 h_v12 h_a1 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v9 h_v10 dropping h_a1 h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v10 v13 _ _ hinv14 h64 h_v10 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 h_v9 dropping h_v10 h_v13 hinv14 s14 v10 v13
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 h_v9 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v14 v15 _ _ hinv16 h64 h_v14 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v4 h_v9 dropping h_v14 h_v15 hinv16 s16 v14 v15
  store_step with Store.apply_rep s17 v9 v16 _ _ hinv17 h64 h_v9 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v4 dropping h_v16 h_v9 hinv17 s17 v16 v9
  store_step with Store.apply_rep s18 v4 v17 _ _ hinv18 h64 h_v4 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying dropping h_v17 h_v4 hinv18 s18 v17 v4
  case_done hinv19 hG with h_v18 in EoCases.__eo_prog_arith_eq_elim_real.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_eq_elim_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2deq_2delim_2dreal.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_eq_elim_real x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_eq_elim_real.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_eq_elim_real
  unfold EoCases.__eo_prog_arith_eq_elim_real.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2deq_2delim_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2deq_2delim_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_eq_elim_real x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2deq_2delim_2dreal.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2deq_2delim_2dreal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2deq_2delim_2dreal_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_eq_elim_real.case_0

theorem eo__24eo_5fprog_5farith_2deq_2delim_2dreal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2deq_2delim_2dreal.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2deq_2delim_2dreal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2deq_2delim_2dreal s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_eq_elim_real x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2deq_2delim_2dreal_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_geq_ite_lift.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_geq_ite_lift.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_ite.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a2 _ _ hinv5 h64 h_v4 h_a2 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v1 v5 _ _ hinv6 h64 h_v1 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 h_v5 hinv6 s6 v1 v5
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with CtorSpec.eo_ite.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_a2 h_a3 h_v8 dropping h_a0 h_v9 hinv10 s10 v9
  store_step with CtorSpec.eo__3e_3d.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a1 h_a2 h_a3 h_v8 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v11 a1 _ _ hinv12 h64 h_v11 h_a1 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a2 h_a3 h_v8 h_v10 dropping h_a1 h_v11 hinv12 s12 v11
  store_step with Store.apply_rep s13 v12 a3 _ _ hinv13 h64 h_v12 h_a3 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a2 h_a3 h_v8 h_v10 dropping h_v12 hinv13 s13 v12
  store_step with Store.apply_rep s14 v10 v13 _ _ hinv14 h64 h_v10 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a2 h_a3 h_v8 dropping h_v10 h_v13 hinv14 s14 v10 v13
  store_step with CtorSpec.eo__3e_3d.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a2 h_a3 h_v8 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v15 a2 _ _ hinv16 h64 h_v15 h_a2 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a3 h_v8 h_v14 dropping h_a2 h_v15 hinv16 s16 v15
  store_step with Store.apply_rep s17 v16 a3 _ _ hinv17 h64 h_v16 h_a3 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v8 h_v14 dropping h_a3 h_v16 hinv17 s17 v16
  store_step with Store.apply_rep s18 v14 v17 _ _ hinv18 h64 h_v14 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v8 dropping h_v14 h_v17 hinv18 s18 v14 v17
  store_step with Store.apply_rep s19 v8 v18 _ _ hinv19 h64 h_v8 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying dropping h_v18 h_v8 hinv19 s19 v18 v8
  case_done hinv20 hG with h_v19 in EoCases.__eo_prog_arith_geq_ite_lift.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_arith_geq_ite_lift` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_arith_geq_ite_lift x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_geq_ite_lift.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_geq_ite_lift
  unfold EoCases.__eo_prog_arith_geq_ite_lift.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_geq_ite_lift x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_arith_geq_ite_lift.case_0

theorem eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_arith_geq_ite_lift x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_geq_norm1_int.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_geq_norm1_int.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__2d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v5 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v4 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 dropping h_v10 h_v9 hinv11 s11 v10 v9
  store_step with Store.apply_rep s12 v4 v11 _ _ hinv12 h64 h_v4 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v4 hinv12 s12 v11 v4
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_arith_geq_norm1_int.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_geq_norm1_int` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_geq_norm1_int x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_geq_norm1_int.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_geq_norm1_int
  unfold EoCases.__eo_prog_arith_geq_norm1_int.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_geq_norm1_int x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_geq_norm1_int.case_0

theorem eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_geq_norm1_int x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_geq_norm1_real.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_geq_norm1_real.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo__2d.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v5 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s10 _ hinv10 h64 as ⟨v11, s11, hinv11, h_v11⟩ growing hG carrying h_v4 h_v9 dropping hinv10 s10
  replace h_v11 := Represents.rep_of_eq h_v11 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  store_step with Store.apply_rep s11 v9 v11 _ _ hinv11 h64 h_v9 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s12, hinv12, h_v12⟩ growing hG carrying h_v4 dropping h_v11 h_v9 hinv11 s11 v11 v9
  store_step with Store.apply_rep s12 v4 v12 _ _ hinv12 h64 h_v4 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s13, hinv13, h_v13⟩ growing hG carrying dropping h_v12 h_v4 hinv12 s12 v12 v4
  case_done hinv13 hG with h_v13 in EoCases.__eo_prog_arith_geq_norm1_real.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_geq_norm1_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_geq_norm1_real x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_geq_norm1_real.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_geq_norm1_real
  unfold EoCases.__eo_prog_arith_geq_norm1_real.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_geq_norm1_real x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_geq_norm1_real.case_0

theorem eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_geq_norm1_real x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dgeq_2dtighten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dgeq_2dtighten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_geq_tighten.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_geq_tighten.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dgeq_2dtighten
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with CtorSpec.eo__3e_3d.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a1 _ _ hinv8 h64 h_v7 h_a1 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v6 dropping h_a1 h_v7 hinv8 s8 v7
  store_step with CtorSpec.eo__2b.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v6 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v6 h_v8 dropping h_a0 h_v9 hinv10 s10 v9
  store_step with CtorSpec.eo__2b.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v6 h_v8 h_v10 dropping hinv11 s11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 1#u32 (1) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v6 h_v8 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v6 h_v8 h_v10 dropping h_v11 h_v12 hinv13 s13 v11 v12
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v6 h_v8 h_v10 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v13 v14 _ _ hinv15 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v6 h_v8 h_v10 dropping h_v13 h_v14 hinv15 s15 v13 v14
  store_step with Store.apply_rep s16 v10 v15 _ _ hinv16 h64 h_v10 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v6 h_v8 dropping h_v10 h_v15 hinv16 s16 v10 v15
  store_step with Store.apply_rep s17 v8 v16 _ _ hinv17 h64 h_v8 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v6 dropping h_v16 h_v8 hinv17 s17 v16 v8
  store_step with Store.apply_rep s18 v6 v17 _ _ hinv18 h64 h_v6 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying dropping h_v17 h_v6 hinv18 s18 v17 v6
  case_done hinv19 hG with h_v18 in EoCases.__eo_prog_arith_geq_tighten.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_geq_tighten` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dgeq_2dtighten.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_geq_tighten x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_geq_tighten.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_geq_tighten
  unfold EoCases.__eo_prog_arith_geq_tighten.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dgeq_2dtighten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dgeq_2dtighten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_geq_tighten x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dgeq_2dtighten.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dgeq_2dtighten
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dgeq_2dtighten_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_geq_tighten.case_0

theorem eo__24eo_5fprog_5farith_2dgeq_2dtighten_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dgeq_2dtighten.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dgeq_2dtighten
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dgeq_2dtighten s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_geq_tighten x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dgeq_2dtighten_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_arith_int_div_total.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_arith_int_div_total.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_arith_int_div_total.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_arith_int_div_total.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v17 h_v4 hinv4 s4 v17 v4
  store_step with CtorSpec.eo_div.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a1 h_v18 dropping h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v18 v21 _ _ hinv8 h64 h_v18 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_a1 dropping h_v18 h_v21 hinv8 s8 v18 v21
  store_step with CtorSpec.eo_div_5ftotal.constant s9 hinv9 h64 as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_a1 h_v22 dropping hinv9 s9
  store_step with Store.apply_rep s10 v23 a0 _ _ hinv10 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a1 h_v22 dropping h_a0 h_v23 hinv10 s10 v23
  store_step with Store.apply_rep s11 v24 a1 _ _ hinv11 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_v22 dropping h_a1 h_v24 hinv11 s11 v24
  store_step with Store.apply_rep s12 v22 v25 _ _ hinv12 h64 h_v22 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying dropping h_v22 h_v25 hinv12 s12 v22 v25
  case_done hinv13 hG with h_v26 in EoCases.__eo_prog_arith_int_div_total.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- Case 0 of `$eo_prog_arith-int-div-total`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s a0 a1 a2 = case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_arith_int_div_total` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_arith_int_div_total x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_int_div_total.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_int_div_total
  unfold EoCases.__eo_prog_arith_int_div_total.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_int_div_total x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_int_div_total.case_0

theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_arith_int_div_total x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total_neg.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total_neg.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  store_step with CtorSpec.eo__3c.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_arith_int_div_total_neg.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v17 h_v4 hinv4 s4 v17 v4
  store_step with CtorSpec.eo_div_5ftotal.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a1 h_v18 dropping h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a1 _ _ hinv7 h64 h_v20 h_a1 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_a1 h_v18 dropping h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v18 v21 _ _ hinv8 h64 h_v18 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 h_a1 dropping h_v18 h_v21 hinv8 s8 v18 v21
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s9 hinv9 h64 as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a0 h_a1 h_v22 dropping hinv9 s9
  store_step with CtorSpec.eo_div_5ftotal.constant s10 hinv10 h64 as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_a0 h_a1 h_v22 h_v23 dropping hinv10 s10
  store_step with Store.apply_rep s11 v24 a0 _ _ hinv11 h64 h_v24 h_a0 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a1 h_v22 h_v23 dropping h_a0 h_v24 hinv11 s11 v24
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s12 hinv12 h64 as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_a1 h_v22 h_v23 h_v25 dropping hinv12 s12
  store_step with Store.apply_rep s13 v26 a1 _ _ hinv13 h64 h_v26 h_a1 (by ns_tac) (by ns_tac) as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying h_v22 h_v23 h_v25 dropping h_a1 h_v26 hinv13 s13 v26
  store_step with Store.apply_rep s14 v25 v27 _ _ hinv14 h64 h_v25 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s15, hinv15, h_v28⟩ growing hG carrying h_v22 h_v23 dropping h_v25 h_v27 hinv14 s14 v25 v27
  store_step with Store.apply_rep s15 v23 v28 _ _ hinv15 h64 h_v23 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying h_v22 dropping h_v23 h_v28 hinv15 s15 v23 v28
  store_step with Store.apply_rep s16 v22 v29 _ _ hinv16 h64 h_v22 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s17, hinv17, h_v30⟩ growing hG carrying dropping h_v22 h_v29 hinv16 s16 v22 v29
  case_done hinv17 hG with h_v30 in EoCases.__eo_prog_arith_int_div_total_neg.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- Case 0 of `$eo_prog_arith-int-div-total-neg`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total_neg.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total_neg.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s a0 a1 a2 = case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_arith_int_div_total_neg` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_arith_int_div_total_neg x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_int_div_total_neg.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_int_div_total_neg
  unfold EoCases.__eo_prog_arith_int_div_total_neg.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_int_div_total_neg x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_int_div_total_neg.case_0

theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_arith_int_div_total_neg x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total_one.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total_one.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_div_5ftotal.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a0 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_arith_int_div_total_one.case_0 using hn_a0

/-- logos's `__eo_prog_arith_int_div_total_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_arith_int_div_total_one x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_int_div_total_one.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_int_div_total_one
  unfold EoCases.__eo_prog_arith_int_div_total_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_int_div_total_one x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_arith_int_div_total_one.case_0

theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_arith_int_div_total_one x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total_over_mod.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total_over_mod.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_div_5ftotal.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_mod_5ftotal.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_v0 h_v1 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_v0 h_v1 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v0 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v0 h_v6 hinv7 s7 v0 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv9 s9 v7 v8
  case_done hinv10 hG with h_v9 in EoCases.__eo_prog_arith_int_div_total_over_mod.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_arith_int_div_total_over_mod` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_arith_int_div_total_over_mod x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_int_div_total_over_mod.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_int_div_total_over_mod
  unfold EoCases.__eo_prog_arith_int_div_total_over_mod.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_int_div_total_over_mod x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_arith_int_div_total_over_mod.case_0

theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_arith_int_div_total_over_mod x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_arith_int_div_total_zero.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_arith_int_div_total_zero.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_div_5ftotal.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v0 h_v4 hinv5 s5 v0 v4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv7 s7 v5 v6
  case_done hinv8 hG with h_v7 in EoCases.__eo_prog_arith_int_div_total_zero.case_0 using hn_a0

/-- logos's `__eo_prog_arith_int_div_total_zero` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_arith_int_div_total_zero x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_arith_int_div_total_zero.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_arith_int_div_total_zero
  unfold EoCases.__eo_prog_arith_int_div_total_zero.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_arith_int_div_total_zero x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_arith_int_div_total_zero.case_0

theorem eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_arith_int_div_total_zero x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
