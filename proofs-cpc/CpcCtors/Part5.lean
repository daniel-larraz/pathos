module

public import CpcChecker.Runtime
public import Cpc.Logos
import all Cpc.Logos
public import PathosProofs.Runtime.Node
public import PathosProofs.Runtime.Embed
public import CpcEmbed

/-!
What the Rust checker's `construct` and `destruct` do with each data
constructor of the embedding, under the names that rust-meta's generated
proofs give them (`CtorSpec.<the Rust name>.construct`, `.destruct`):
`construct` on handles of the fields gives a handle of the value, and
`destruct` on a handle of a value finds handles of its fields exactly when
the value has that constructor. Each is the generic lemma of pathos's
`Runtime/Node.lean` with the inversion of the constructor's tree.

The constructors the runtime does not store as a node over their fields
(the stuck term, applications, object literals, variables) are not here.

Written by lean-meta with the embedding, for pathos's proofs (its
`CpcCtors.lean`); `CpcChecker` is the Lean of the compiled checker.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.internalConstructors false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 10000000

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- `$emb_sm.bvsge`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvsge.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvsge args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvsge x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvsge args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvsge.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvsge x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsge t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvsge x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsge t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvsge (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvsge hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvshl`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvshl.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvshl args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvshl x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvshl args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvshl.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvshl x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvshl t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvshl x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvshl t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvshl (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvshl hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvlshr`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvlshr.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvlshr args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvlshr x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvlshr args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvlshr.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvlshr x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvlshr t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvlshr x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvlshr t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvlshr (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvlshr hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvashr`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvashr.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvashr args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvashr x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvashr args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvashr.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvashr x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvashr t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvashr x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvashr t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvashr (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvashr hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.zero_extend`. -/
theorem CtorSpec.eo__24emb_5fsm_2ezero_5fextend.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ezero_5fextend args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.zero_extend x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ezero_5fextend args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ezero_5fextend.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.zero_extend x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ezero_5fextend t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.zero_extend x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ezero_5fextend t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ezero_5fextend (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_zero_extend hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.sign_extend`. -/
theorem CtorSpec.eo__24emb_5fsm_2esign_5fextend.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2esign_5fextend args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.sign_extend x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2esign_5fextend args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2esign_5fextend.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.sign_extend x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2esign_5fextend t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.sign_extend x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2esign_5fextend t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2esign_5fextend (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_sign_extend hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.rotate_left`. -/
theorem CtorSpec.eo__24emb_5fsm_2erotate_5fleft.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2erotate_5fleft args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.rotate_left x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2erotate_5fleft args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2erotate_5fleft.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.rotate_left x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2erotate_5fleft t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.rotate_left x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2erotate_5fleft t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2erotate_5fleft (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_rotate_left hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.rotate_right`. -/
theorem CtorSpec.eo__24emb_5fsm_2erotate_5fright.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2erotate_5fright args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.rotate_right x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2erotate_5fright args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2erotate_5fright.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.rotate_right x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2erotate_5fright t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.rotate_right x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2erotate_5fright t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2erotate_5fright (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_rotate_right hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvuaddo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvuaddo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvuaddo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvuaddo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvuaddo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvuaddo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvuaddo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvuaddo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvuaddo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvuaddo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvuaddo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvuaddo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvnego`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvnego.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvnego args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvnego x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvnego args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2ebvnego.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvnego x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvnego t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvnego x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvnego t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvnego (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_bvnego hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvsaddo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvsaddo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvsaddo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvsaddo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvsaddo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvsaddo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvsaddo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsaddo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvsaddo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsaddo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvsaddo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvsaddo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvumulo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvumulo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvumulo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvumulo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvumulo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvumulo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvumulo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvumulo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvumulo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvumulo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvumulo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvumulo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvsmulo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvsmulo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvsmulo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvsmulo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvsmulo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvsmulo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvsmulo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsmulo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvsmulo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsmulo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvsmulo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvsmulo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvusubo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvusubo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvusubo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvusubo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvusubo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvusubo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvusubo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvusubo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvusubo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvusubo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvusubo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvusubo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvssubo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvssubo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvssubo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvssubo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvssubo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvssubo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvssubo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvssubo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvssubo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvssubo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvssubo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvssubo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bvsdivo`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebvsdivo.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebvsdivo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bvsdivo x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebvsdivo args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebvsdivo.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bvsdivo x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsdivo t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bvsdivo x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebvsdivo t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebvsdivo (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bvsdivo hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.seq.empty`. -/
theorem CtorSpec.eo__24emb_5fsm_2eseq_2eempty.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eseq_2eempty args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.seq_empty x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eseq_2eempty args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2eseq_2eempty.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType), x = Smtm.SmtTerm.seq_empty x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_2eempty t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType), x ≠ Smtm.SmtTerm.seq_empty x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_2eempty t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eseq_2eempty (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_seq_empty hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.len`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2elen.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2elen args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_len x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2elen args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2elen.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_len x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2elen t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_len x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2elen t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2elen (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_len hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.++`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2e_2b_2b.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2e_2b_2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_concat x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2e_2b_2b args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2e_2b_2b.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_concat x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2e_2b_2b t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_concat x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2e_2b_2b t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2e_2b_2b (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_concat hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.substr`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2esubstr.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2esubstr args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_substr x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2esubstr args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2esubstr.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_substr x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2esubstr t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_substr x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2esubstr t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2esubstr (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_substr hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.contains`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2econtains.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2econtains args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_contains x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2econtains args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2econtains.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_contains x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2econtains t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_contains x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2econtains t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2econtains (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_contains hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.replace`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_replace x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_replace x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_replace x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2ereplace (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_replace hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.indexof`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eindexof.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_indexof x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2eindexof.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_indexof x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_indexof x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eindexof (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_indexof hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.at`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eat.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_at x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eat args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2eat.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_at x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eat t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_at x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eat t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eat (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_at hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.prefixof`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eprefixof.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eprefixof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_prefixof x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eprefixof args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2eprefixof.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_prefixof x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eprefixof t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_prefixof x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eprefixof t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eprefixof (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_prefixof hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.suffixof`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2esuffixof.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2esuffixof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_suffixof x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2esuffixof args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2esuffixof.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_suffixof x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2esuffixof t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_suffixof x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2esuffixof t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2esuffixof (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_suffixof hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.rev`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2erev.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2erev args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_rev x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2erev args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2erev.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_rev x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2erev t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_rev x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2erev t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2erev (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_rev hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.update`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eupdate.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eupdate args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_update x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eupdate args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2eupdate.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_update x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eupdate t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_update x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eupdate t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eupdate (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_update hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.to_lower`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5flower.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5flower args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_to_lower x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5flower args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5flower.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_to_lower x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5flower t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_to_lower x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5flower t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eto_5flower (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_to_lower hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.to_upper`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fupper.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fupper args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_to_upper x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fupper args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fupper.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_to_upper x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fupper t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_to_upper x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fupper t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fupper (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_to_upper hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.to_code`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fcode.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fcode args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_to_code x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fcode args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fcode.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_to_code x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fcode t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_to_code x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fcode t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fcode (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_to_code hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.from_code`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2efrom_5fcode.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fcode args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_from_code x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fcode args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2efrom_5fcode.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_from_code x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fcode t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_from_code x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fcode t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fcode (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_from_code hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.is_digit`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eis_5fdigit.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eis_5fdigit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_is_digit x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eis_5fdigit args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2eis_5fdigit.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_is_digit x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eis_5fdigit t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_is_digit x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eis_5fdigit t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eis_5fdigit (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_is_digit hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.to_int`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fint.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_to_int x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fint args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fint.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_to_int x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fint t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_to_int x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fint t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fint (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_to_int hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.from_int`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2efrom_5fint.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_from_int x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fint args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2efrom_5fint.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_from_int x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fint t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_from_int x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fint t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2efrom_5fint (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_from_int hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.<`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2e_3c.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_lt x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2e_3c.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_lt x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_lt x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2e_3c (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_lt hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.<=`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2e_3c_3d.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c_3d args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_leq x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c_3d args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2e_3c_3d.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_leq x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c_3d t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_leq x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2e_3c_3d t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2e_3c_3d (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_leq hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.replace_all`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fall.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_replace_all x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fall args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fall.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_replace_all x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fall t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_replace_all x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fall t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fall (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_replace_all hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.replace_re`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fre.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_replace_re x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fre.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_replace_re x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_replace_re x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_replace_re hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.replace_re_all`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_replace_re_all x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_replace_re_all x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_replace_re_all x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2ereplace_5fre_5fall (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_replace_re_all hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.indexof_re`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eindexof_5fre.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_indexof_re x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2eindexof_5fre.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_indexof_re x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_indexof_re x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_indexof_re hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.allchar`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2eallchar.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2eallchar args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_allchar)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eallchar args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]

theorem CtorSpec.eo__24emb_5fsm_2ere_2eallchar.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5fsm_2ere_2eallchar ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_allchar)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eallchar hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]

theorem CtorSpec.eo__24emb_5fsm_2ere_2eallchar.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtTerm.re_allchar ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eallchar t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtTerm.re_allchar) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eallchar t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2eallchar (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtTerm_re_allchar hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.none`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2enone.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2enone args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_none)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2enone args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]

theorem CtorSpec.eo__24emb_5fsm_2ere_2enone.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5fsm_2ere_2enone ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_none)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5fsm_2ere_2enone hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]

theorem CtorSpec.eo__24emb_5fsm_2ere_2enone.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtTerm.re_none ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2enone t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtTerm.re_none) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2enone t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2enone (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtTerm_re_none hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.all`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2eall.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2eall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eall args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]

theorem CtorSpec.eo__24emb_5fsm_2ere_2eall.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5fsm_2ere_2eall ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eall hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]

theorem CtorSpec.eo__24emb_5fsm_2ere_2eall.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtTerm.re_all ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eall t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtTerm.re_all) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eall t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2eall (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtTerm_re_all hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.to_re`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fre.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_to_re x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fre args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2estr_2eto_5fre.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_to_re x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fre t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_to_re x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fre t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eto_5fre (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_str_to_re hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.*`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2e_2a.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2a args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_mult x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2e_2a args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2ere_2e_2a.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_mult x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2a t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_mult x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2a t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2e_2a (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_re_mult hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.+`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2e_2b.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_plus x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2ere_2e_2b.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_plus x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_plus x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2e_2b (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_re_plus hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.^`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2e_5e.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2e_5e args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_exp x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2e_5e args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2e_5e.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_exp x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_5e t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_exp x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_5e t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2e_5e (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_re_exp hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.opt`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2eopt.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2eopt args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_opt x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eopt args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2ere_2eopt.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_opt x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eopt t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_opt x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eopt t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2eopt (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_re_opt hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.comp`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2ecomp.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2ecomp args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_comp x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2ecomp args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2ere_2ecomp.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_comp x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2ecomp t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_comp x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2ecomp t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2ecomp (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_re_comp hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.range`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2erange.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2erange args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_range x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2erange args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2erange.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_range x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2erange t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_range x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2erange t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2erange (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_re_range hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.++`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2e_2b_2b.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b_2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_concat x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b_2b args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2e_2b_2b.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_concat x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b_2b t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_concat x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2e_2b_2b t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2e_2b_2b (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_re_concat hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.inter`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2einter.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2einter args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_inter x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2einter args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2einter.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_inter x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2einter t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_inter x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2einter t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2einter (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_re_inter hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.union`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2eunion.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2eunion args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_union x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eunion args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2eunion.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_union x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eunion t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_union x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eunion t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2eunion (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_re_union hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.diff`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2ediff.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2ediff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_diff x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2ediff args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2ediff.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_diff x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2ediff t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_diff x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2ediff t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2ediff (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_re_diff hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.re.loop`. -/
theorem CtorSpec.eo__24emb_5fsm_2ere_2eloop.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ere_2eloop args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.re_loop x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ere_2eloop args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ere_2eloop.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.re_loop x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eloop t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.re_loop x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ere_2eloop t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ere_2eloop (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_re_loop hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.in_re`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2ein_5fre.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2ein_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_in_re x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2ein_5fre args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2ein_5fre.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_in_re x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ein_5fre t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_in_re x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2ein_5fre t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2ein_5fre (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_str_in_re hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.seq.unit`. -/
theorem CtorSpec.eo__24emb_5fsm_2eseq_2eunit.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eseq_2eunit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.seq_unit x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eseq_2eunit args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2eseq_2eunit.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.seq_unit x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_2eunit t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.seq_unit x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_2eunit t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eseq_2eunit (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_seq_unit hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.seq.nth`. -/
theorem CtorSpec.eo__24emb_5fsm_2eseq_2enth.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eseq_2enth args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.seq_nth x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eseq_2enth args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eseq_2enth.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.seq_nth x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_2enth t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.seq_nth x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_2enth t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eseq_2enth (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_seq_nth hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.str.indexof_re_split`. -/
theorem CtorSpec.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.str_indexof_re_split x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.str_indexof_re_split x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.str_indexof_re_split x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_str_indexof_re_split hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.seq_diff`. -/
theorem CtorSpec.eo__24emb_5fsm_2eseq_5fdiff.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eseq_5fdiff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.seq_diff x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eseq_5fdiff args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eseq_5fdiff.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.seq_diff x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_5fdiff t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.seq_diff x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eseq_5fdiff t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eseq_5fdiff (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_seq_diff hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.@strings_occur_index`. -/
theorem CtorSpec.eo__24emb_5fsm_2e_40strings_5foccur_5findex.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm._at_strings_occur_index x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2e_40strings_5foccur_5findex.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm._at_strings_occur_index x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm._at_strings_occur_index x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm__at_strings_occur_index hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.@strings_occur_index_re`. -/
theorem CtorSpec.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm._at_strings_occur_index_re x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm._at_strings_occur_index_re x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm._at_strings_occur_index_re x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm__at_strings_occur_index_re hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.choice`. -/
theorem CtorSpec.eo__24emb_5fsm_2echoice.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Smtm.SmtType} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2echoice args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.choice x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2echoice args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2echoice.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Smtm.SmtType) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.choice x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2echoice t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Smtm.SmtType) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.choice x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2echoice t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2echoice (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_choice hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.empty`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2eempty.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2eempty args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_empty x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2eempty args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2eset_2eempty.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType), x = Smtm.SmtTerm.set_empty x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2eempty t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType), x ≠ Smtm.SmtTerm.set_empty x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2eempty t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2eempty (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_set_empty hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.singleton`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2esingleton.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2esingleton args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_singleton x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2esingleton args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2eset_2esingleton.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.set_singleton x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2esingleton t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.set_singleton x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2esingleton t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2esingleton (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_set_singleton hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.union`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2eunion.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2eunion args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_union x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2eunion args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eset_2eunion.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.set_union x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2eunion t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.set_union x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2eunion t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2eunion (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_set_union hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.inter`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2einter.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2einter args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_inter x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2einter args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eset_2einter.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.set_inter x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2einter t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.set_inter x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2einter t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2einter (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_set_inter hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.minus`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2eminus.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2eminus args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_minus x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2eminus args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eset_2eminus.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.set_minus x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2eminus t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.set_minus x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2eminus t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2eminus (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_set_minus hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.member`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2emember.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2emember args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_member x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2emember args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eset_2emember.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.set_member x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2emember t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.set_member x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2emember t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2emember (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_set_member hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.set.subset`. -/
theorem CtorSpec.eo__24emb_5fsm_2eset_2esubset.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eset_2esubset args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.set_subset x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eset_2esubset args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eset_2esubset.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.set_subset x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2esubset t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.set_subset x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eset_2esubset t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eset_2esubset (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_set_subset hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm./`. -/
theorem CtorSpec.eo__24emb_5fsm_2e_2f.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2e_2f args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.qdiv x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2e_2f args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2e_2f.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.qdiv x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_2f t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.qdiv x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_2f t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2e_2f (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_qdiv hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm./_total`. -/
theorem CtorSpec.eo__24emb_5fsm_2e_2f_5ftotal.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2e_2f_5ftotal args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.qdiv_total x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2e_2f_5ftotal args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2e_2f_5ftotal.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.qdiv_total x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_2f_5ftotal t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.qdiv_total x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2e_2f_5ftotal t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2e_2f_5ftotal (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_qdiv_total hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.forall`. -/
theorem CtorSpec.eo__24emb_5fsm_2eforall.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Smtm.SmtType} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eforall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.forall x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eforall args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eforall.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Smtm.SmtType) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.forall x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eforall t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Smtm.SmtType) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.forall x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eforall t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eforall (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_forall hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.exists`. -/
theorem CtorSpec.eo__24emb_5fsm_2eexists.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Smtm.SmtType} {a2 : Term} {x2 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eexists args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.exists x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eexists args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eexists.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Smtm.SmtType) (x2 : Smtm.SmtTerm), x = Smtm.SmtTerm.exists x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eexists t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Smtm.SmtType) (x2 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.exists x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eexists t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eexists (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_SmtTerm_exists hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2
          exact Or.inl ⟨f0, f1, f2, v, x0, x1, x2, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.bind`. -/
theorem CtorSpec.eo__24emb_5fsm_2ebind.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtBindings} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2ebind args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.bind x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2ebind args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2ebind.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtBindings) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.bind x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebind t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtBindings) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.bind x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2ebind t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2ebind (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_bind hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.int_to_bv`. -/
theorem CtorSpec.eo__24emb_5fsm_2eint_5fto_5fbv.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm} {a1 : Term} {x1 : Smtm.SmtTerm}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eint_5fto_5fbv args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.int_to_bv x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eint_5fto_5fbv args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fsm_2eint_5fto_5fbv.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x = Smtm.SmtTerm.int_to_bv x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eint_5fto_5fbv t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm) (x1 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.int_to_bv x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eint_5fto_5fbv t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eint_5fto_5fbv (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtTerm_int_to_bv hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.ubv_to_int`. -/
theorem CtorSpec.eo__24emb_5fsm_2eubv_5fto_5fint.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2eubv_5fto_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.ubv_to_int x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2eubv_5fto_5fint args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2eubv_5fto_5fint.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.ubv_to_int x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eubv_5fto_5fint t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.ubv_to_int x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2eubv_5fto_5fint t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2eubv_5fto_5fint (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_ubv_to_int hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_sm.sbv_to_int`. -/
theorem CtorSpec.eo__24emb_5fsm_2esbv_5fto_5fint.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtTerm}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fsm_2esbv_5fto_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtTerm.sbv_to_int x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fsm_2esbv_5fto_5fint args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm] using hr
    · simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm]
      exact h0.2

theorem CtorSpec.eo__24emb_5fsm_2esbv_5fto_5fint.destruct {s : Store} {t : Term} {x : Smtm.SmtTerm}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtTerm), x = Smtm.SmtTerm.sbv_to_int x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2esbv_5fto_5fint t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtTerm), x ≠ Smtm.SmtTerm.sbv_to_int x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fsm_2esbv_5fto_5fint t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fsm_2esbv_5fto_5fint (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtTerm_sbv_to_int hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtTerm, Embed.emb_SmtTerm] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtTerm, Embed.enc_SmtTerm]), hd⟩

/-- `$emb_tsm.None`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eNone.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eNone args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.None)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eNone args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eNone.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5ftsm_2eNone ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.None)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5ftsm_2eNone hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eNone.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtType.None ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eNone t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtType.None) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eNone t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eNone (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtType_None hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Bool`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eBool.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eBool args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Bool)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eBool args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eBool.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5ftsm_2eBool ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Bool)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5ftsm_2eBool hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eBool.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtType.Bool ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eBool t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtType.Bool) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eBool t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eBool (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtType_Bool hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Int`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eInt.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eInt args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eInt args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eInt.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5ftsm_2eInt ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5ftsm_2eInt hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eInt.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtType.Int ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eInt t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtType.Int) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eInt t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eInt (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtType_Int hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Real`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eReal.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eReal args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Real)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eReal args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eReal.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5ftsm_2eReal ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Real)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5ftsm_2eReal hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eReal.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtType.Real ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eReal t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtType.Real) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eReal t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eReal (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtType_Real hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.RegLan`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eRegLan.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eRegLan args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.RegLan)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eRegLan args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eRegLan.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5ftsm_2eRegLan ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.RegLan)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5ftsm_2eRegLan hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eRegLan.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtType.RegLan ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eRegLan t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtType.RegLan) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eRegLan t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eRegLan (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtType_RegLan hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.BitVec`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eBitVec.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_Nat}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eBitVec args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.BitVec x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eBitVec args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact h0.2

theorem CtorSpec.eo__24emb_5ftsm_2eBitVec.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_Nat), x = Smtm.SmtType.BitVec x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eBitVec t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_Nat), x ≠ Smtm.SmtType.BitVec x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eBitVec t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eBitVec (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtType_BitVec hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Map`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eMap.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType} {a1 : Term} {x1 : Smtm.SmtType}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eMap args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Map x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eMap args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5ftsm_2eMap.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType) (x1 : Smtm.SmtType), x = Smtm.SmtType.Map x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eMap t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType) (x1 : Smtm.SmtType), x ≠ Smtm.SmtType.Map x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eMap t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eMap (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtType_Map hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Set`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eSet.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eSet args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Set x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eSet args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact h0.2

theorem CtorSpec.eo__24emb_5ftsm_2eSet.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType), x = Smtm.SmtType.Set x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eSet t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType), x ≠ Smtm.SmtType.Set x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eSet t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eSet (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtType_Set hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Seq`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eSeq.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eSeq args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Seq x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eSeq args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact h0.2

theorem CtorSpec.eo__24emb_5ftsm_2eSeq.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType), x = Smtm.SmtType.Seq x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eSeq t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType), x ≠ Smtm.SmtType.Seq x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eSeq t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eSeq (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtType_Seq hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Char`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eChar.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eChar args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Char)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eChar args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eChar.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5ftsm_2eChar ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Char)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5ftsm_2eChar hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp [Embed.embedded_emb_SmtType, Embed.emb_SmtType]

theorem CtorSpec.eo__24emb_5ftsm_2eChar.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Smtm.SmtType.Char ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eChar t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Smtm.SmtType.Char) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eChar t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eChar (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_SmtType_Char hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.Datatype`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eDatatype.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Smtm.SmtDatatypeDecl}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eDatatype args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.Datatype x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eDatatype args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5ftsm_2eDatatype.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Smtm.SmtDatatypeDecl), x = Smtm.SmtType.Datatype x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eDatatype t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Smtm.SmtDatatypeDecl), x ≠ Smtm.SmtType.Datatype x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eDatatype t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eDatatype (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtType_Datatype hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.TypeRef`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eTypeRef.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eTypeRef args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.TypeRef x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eTypeRef args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact h0.2

theorem CtorSpec.eo__24emb_5ftsm_2eTypeRef.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String), x = Smtm.SmtType.TypeRef x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eTypeRef t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String), x ≠ Smtm.SmtType.TypeRef x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eTypeRef t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eTypeRef (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtType_TypeRef hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.USort`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eUSort.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_Nat}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eUSort args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.USort x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eUSort args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact h0.2

theorem CtorSpec.eo__24emb_5ftsm_2eUSort.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_Nat), x = Smtm.SmtType.USort x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eUSort t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_Nat), x ≠ Smtm.SmtType.USort x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eUSort t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eUSort (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_SmtType_USort hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.FunType`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eFunType.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType} {a1 : Term} {x1 : Smtm.SmtType}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eFunType args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.FunType x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eFunType args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5ftsm_2eFunType.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType) (x1 : Smtm.SmtType), x = Smtm.SmtType.FunType x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eFunType t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType) (x1 : Smtm.SmtType), x ≠ Smtm.SmtType.FunType x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eFunType t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eFunType (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtType_FunType hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- `$emb_tsm.DtcAppType`. -/
theorem CtorSpec.eo__24emb_5ftsm_2eDtcAppType.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Smtm.SmtType} {a1 : Term} {x1 : Smtm.SmtType}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5ftsm_2eDtcAppType args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Smtm.SmtType.DtcAppType x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5ftsm_2eDtcAppType args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_SmtType, Embed.enc_SmtType] using hr
    · simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5ftsm_2eDtcAppType.destruct {s : Store} {t : Term} {x : Smtm.SmtType}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Smtm.SmtType) (x1 : Smtm.SmtType), x = Smtm.SmtType.DtcAppType x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eDtcAppType t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Smtm.SmtType) (x1 : Smtm.SmtType), x ≠ Smtm.SmtType.DtcAppType x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5ftsm_2eDtcAppType t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5ftsm_2eDtcAppType (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_SmtType_DtcAppType hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_SmtType, Embed.emb_SmtType] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_SmtType, Embed.enc_SmtType]), hd⟩

/-- The user operator `Int`. -/
theorem CtorSpec.eo_Int.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Int args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Int args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_Int.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Int ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Int hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `Real`. -/
theorem CtorSpec.eo_Real.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Real args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Real)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Real args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_Real.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Real ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Real)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Real hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `BitVec`. -/
theorem CtorSpec.eo_BitVec.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_BitVec args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.BitVec)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_BitVec args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_BitVec.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_BitVec ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.BitVec)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_BitVec hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `Char`. -/
theorem CtorSpec.eo_Char.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Char args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Char)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Char args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_Char.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Char ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Char)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Char hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `Seq`. -/
theorem CtorSpec.eo_Seq.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Seq args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Seq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Seq args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_Seq.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Seq ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Seq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Seq hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@Pair`. -/
theorem CtorSpec.eo__40_40Pair.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40Pair args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_Pair)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40Pair args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40_40Pair.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40Pair ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_Pair)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40Pair hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@pair`. -/
theorem CtorSpec.eo__40_40pair.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40pair args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_pair)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40pair args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40_40pair.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40pair ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_pair)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40pair hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@TypedList`. -/
theorem CtorSpec.eo__40_40TypedList.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40TypedList args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_TypedList)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40TypedList args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40_40TypedList.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40TypedList ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_TypedList)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40TypedList hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@TypedList.nil`. -/
theorem CtorSpec.eo__40_40TypedList_2enil.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40TypedList_2enil args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_TypedList_nil)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40TypedList_2enil args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40_40TypedList_2enil.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40TypedList_2enil ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_TypedList_nil)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40TypedList_2enil hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@TypedList.cons`. -/
theorem CtorSpec.eo__40_40TypedList_2econs.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40TypedList_2econs args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40TypedList_2econs args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40_40TypedList_2econs.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40TypedList_2econs ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40TypedList_2econs hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `ite`. -/
theorem CtorSpec.eo_ite.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_ite args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.ite)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_ite args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_ite.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_ite ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.ite)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_ite hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `not`. -/
theorem CtorSpec.eo_not.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_not args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.not)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_not args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_not.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_not ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.not)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_not hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `or`. -/
theorem CtorSpec.eo_or.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_or args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.or)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_or args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_or.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_or ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.or)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_or hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `and`. -/
theorem CtorSpec.eo_and.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_and args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.and)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_and args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_and.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_and ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.and)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_and hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `=>`. -/
theorem CtorSpec.eo__3d_3e.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__3d_3e args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.imp)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__3d_3e args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__3d_3e.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__3d_3e ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.imp)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__3d_3e hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `xor`. -/
theorem CtorSpec.eo_xor.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_xor args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.xor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_xor args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_xor.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_xor ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.xor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_xor hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `=`. -/
theorem CtorSpec.eo__3d.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__3d args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.eq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__3d args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__3d.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__3d ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.eq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__3d hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `lambda`. -/
theorem CtorSpec.eo_lambda.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_lambda args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.lambda)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_lambda args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_lambda.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_lambda ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.lambda)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_lambda hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `distinct`. -/
theorem CtorSpec.eo_distinct.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_distinct args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.distinct)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_distinct args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_distinct.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_distinct ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.distinct)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_distinct hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@purify`. -/
theorem CtorSpec.eo__40purify.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40purify args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_purify)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40purify args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40purify.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40purify ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_purify)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40purify hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `+`. -/
theorem CtorSpec.eo__2b.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.plus)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__2b args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__2b.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__2b ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.plus)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__2b hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `-`. -/
theorem CtorSpec.eo__2d.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__2d args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.neg)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__2d args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__2d.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__2d ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.neg)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__2d hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `*`. -/
theorem CtorSpec.eo__2a.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__2a args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.mult)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__2a args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__2a.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__2a ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.mult)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__2a hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `<`. -/
theorem CtorSpec.eo__3c.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__3c args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.lt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__3c args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__3c.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__3c ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.lt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__3c hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `<=`. -/
theorem CtorSpec.eo__3c_3d.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__3c_3d args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.leq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__3c_3d args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__3c_3d.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__3c_3d ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.leq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__3c_3d hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `>`. -/
theorem CtorSpec.eo__3e.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__3e args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.gt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__3e args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__3e.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__3e ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.gt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__3e hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `>=`. -/
theorem CtorSpec.eo__3e_3d.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__3e_3d args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.geq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__3e_3d args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__3e_3d.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__3e_3d ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.geq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__3e_3d hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `to_real`. -/
theorem CtorSpec.eo_to_5freal.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_to_5freal args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.to_real)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_to_5freal args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_to_5freal.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_to_5freal ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.to_real)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_to_5freal hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `to_int`. -/
theorem CtorSpec.eo_to_5fint.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_to_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_to_5fint args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_to_5fint.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_to_5fint ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_to_5fint hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `is_int`. -/
theorem CtorSpec.eo_is_5fint.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_is_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.is_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_is_5fint args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_is_5fint.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_is_5fint ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.is_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_is_5fint hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `abs`. -/
theorem CtorSpec.eo_abs.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_abs args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.abs)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_abs args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_abs.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_abs ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.abs)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_abs hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `$eoo_-.2`. -/
theorem CtorSpec.eo__24eoo_5f_2d_2e2.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24eoo_5f_2d_2e2 args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.__eoo_neg_2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24eoo_5f_2d_2e2 args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eoo_5f_2d_2e2.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24eoo_5f_2d_2e2 ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.__eoo_neg_2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24eoo_5f_2d_2e2 hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `div`. -/
theorem CtorSpec.eo_div.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_div args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.div)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_div args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_div.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_div ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.div)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_div hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `mod`. -/
theorem CtorSpec.eo_mod.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_mod args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.mod)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_mod args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_mod.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_mod ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.mod)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_mod hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `divisible`. -/
theorem CtorSpec.eo_divisible.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_divisible args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.divisible)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_divisible args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_divisible.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_divisible ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.divisible)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_divisible hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `int.pow2`. -/
theorem CtorSpec.eo_int_2epow2.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_int_2epow2 args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.int_pow2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_int_2epow2 args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_int_2epow2.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_int_2epow2 ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.int_pow2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_int_2epow2 hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `int.log2`. -/
theorem CtorSpec.eo_int_2elog2.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_int_2elog2 args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.int_log2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_int_2elog2 args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_int_2elog2.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_int_2elog2 ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.int_log2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_int_2elog2 hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `int.ispow2`. -/
theorem CtorSpec.eo_int_2eispow2.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_int_2eispow2 args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.int_ispow2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_int_2eispow2 args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_int_2eispow2.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_int_2eispow2 ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.int_ispow2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_int_2eispow2 hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `div_total`. -/
theorem CtorSpec.eo_div_5ftotal.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_div_5ftotal args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.div_total)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_div_5ftotal args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_div_5ftotal.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_div_5ftotal ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.div_total)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_div_5ftotal hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `mod_total`. -/
theorem CtorSpec.eo_mod_5ftotal.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_mod_5ftotal args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.mod_total)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_mod_5ftotal args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_mod_5ftotal.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_mod_5ftotal ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.mod_total)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_mod_5ftotal hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@int_div_by_zero`. -/
theorem CtorSpec.eo__40int_5fdiv_5fby_5fzero.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40int_5fdiv_5fby_5fzero args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_int_div_by_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40int_5fdiv_5fby_5fzero args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40int_5fdiv_5fby_5fzero.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40int_5fdiv_5fby_5fzero ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_int_div_by_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40int_5fdiv_5fby_5fzero hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@mod_by_zero`. -/
theorem CtorSpec.eo__40mod_5fby_5fzero.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40mod_5fby_5fzero args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_mod_by_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40mod_5fby_5fzero args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40mod_5fby_5fzero.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40mod_5fby_5fzero ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_mod_by_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40mod_5fby_5fzero hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `Array`. -/
theorem CtorSpec.eo_Array.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Array args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Array)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Array args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_Array.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Array ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Array)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Array hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `select`. -/
theorem CtorSpec.eo_select.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_select args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.select)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_select args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_select.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_select ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.select)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_select hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `store`. -/
theorem CtorSpec.eo_store.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_store args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.store)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_store args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_store.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_store ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.store)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_store hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@array_deq_diff`. -/
theorem CtorSpec.eo__40array_5fdeq_5fdiff.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40array_5fdeq_5fdiff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_array_deq_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40array_5fdeq_5fdiff args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40array_5fdeq_5fdiff.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40array_5fdeq_5fdiff ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_array_deq_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40array_5fdeq_5fdiff hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@bvsize`. -/
theorem CtorSpec.eo__40bvsize.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40bvsize args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_bvsize)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40bvsize args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__40bvsize.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40bvsize ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_bvsize)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40bvsize hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `concat`. -/
theorem CtorSpec.eo_concat.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_concat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.concat)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_concat args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_concat.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_concat ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.concat)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_concat hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvnot`. -/
theorem CtorSpec.eo_bvnot.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvnot args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnot)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvnot args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvnot.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvnot ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnot)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvnot hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvand`. -/
theorem CtorSpec.eo_bvand.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvand args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvand)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvand args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvand.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvand ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvand)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvand hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvor`. -/
theorem CtorSpec.eo_bvor.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvor args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvor args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvor.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvor ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvor hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvnand`. -/
theorem CtorSpec.eo_bvnand.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvnand args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnand)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvnand args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvnand.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvnand ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnand)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvnand hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvnor`. -/
theorem CtorSpec.eo_bvnor.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvnor args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvnor args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvnor.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvnor ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvnor hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvxor`. -/
theorem CtorSpec.eo_bvxor.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvxor args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvxor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvxor args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvxor.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvxor ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvxor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvxor hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvxnor`. -/
theorem CtorSpec.eo_bvxnor.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvxnor args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvxnor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvxnor args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvxnor.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvxnor ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvxnor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvxnor hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvcomp`. -/
theorem CtorSpec.eo_bvcomp.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvcomp args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvcomp)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvcomp args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo_bvcomp.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvcomp ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvcomp)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvcomp hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]


end pathos_compiled_checker
