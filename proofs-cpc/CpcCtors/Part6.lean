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

/-- The user operator `bvneg`. -/
theorem CtorSpec.eo_bvneg.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvneg args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvneg)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvneg args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvneg.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvneg ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvneg)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvneg hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvadd`. -/
theorem CtorSpec.eo_bvadd.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvadd args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvadd)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvadd args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvadd.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvadd ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvadd)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvadd hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvmul`. -/
theorem CtorSpec.eo_bvmul.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvmul args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvmul)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvmul args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvmul.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvmul ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvmul)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvmul hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvudiv`. -/
theorem CtorSpec.eo_bvudiv.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvudiv args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvudiv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvudiv args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvudiv.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvudiv ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvudiv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvudiv hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvurem`. -/
theorem CtorSpec.eo_bvurem.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvurem args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvurem)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvurem args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvurem.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvurem ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvurem)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvurem hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsub`. -/
theorem CtorSpec.eo_bvsub.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsub args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsub)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsub args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsub.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsub ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsub)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsub hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsdiv`. -/
theorem CtorSpec.eo_bvsdiv.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsdiv args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsdiv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsdiv args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsdiv.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsdiv ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsdiv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsdiv hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsrem`. -/
theorem CtorSpec.eo_bvsrem.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsrem args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsrem)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsrem args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsrem.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsrem ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsrem)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsrem hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsmod`. -/
theorem CtorSpec.eo_bvsmod.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsmod args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsmod)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsmod args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsmod.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsmod ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsmod)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsmod hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvult`. -/
theorem CtorSpec.eo_bvult.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvult args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvult)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvult args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvult.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvult ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvult)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvult hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvule`. -/
theorem CtorSpec.eo_bvule.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvule args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvule)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvule args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvule.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvule ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvule)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvule hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvugt`. -/
theorem CtorSpec.eo_bvugt.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvugt args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvugt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvugt args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvugt.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvugt ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvugt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvugt hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvuge`. -/
theorem CtorSpec.eo_bvuge.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvuge args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvuge)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvuge args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvuge.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvuge ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvuge)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvuge hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvslt`. -/
theorem CtorSpec.eo_bvslt.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvslt args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvslt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvslt args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvslt.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvslt ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvslt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvslt hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsle`. -/
theorem CtorSpec.eo_bvsle.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsle args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsle)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsle args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsle.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsle ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsle)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsle hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsgt`. -/
theorem CtorSpec.eo_bvsgt.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsgt args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsgt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsgt args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsgt.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsgt ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsgt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsgt hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsge`. -/
theorem CtorSpec.eo_bvsge.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsge args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsge)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsge args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsge.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsge ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsge)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsge hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvshl`. -/
theorem CtorSpec.eo_bvshl.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvshl args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvshl)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvshl args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvshl.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvshl ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvshl)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvshl hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvlshr`. -/
theorem CtorSpec.eo_bvlshr.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvlshr args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvlshr)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvlshr args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvlshr.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvlshr ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvlshr)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvlshr hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvashr`. -/
theorem CtorSpec.eo_bvashr.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvashr args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvashr)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvashr args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvashr.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvashr ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvashr)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvashr hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvite`. -/
theorem CtorSpec.eo_bvite.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvite args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvite)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvite args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvite.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvite ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvite)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvite hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvuaddo`. -/
theorem CtorSpec.eo_bvuaddo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvuaddo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvuaddo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvuaddo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvuaddo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvuaddo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvuaddo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvuaddo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvnego`. -/
theorem CtorSpec.eo_bvnego.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvnego args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnego)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvnego args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvnego.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvnego ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvnego)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvnego hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsaddo`. -/
theorem CtorSpec.eo_bvsaddo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsaddo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsaddo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsaddo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsaddo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsaddo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsaddo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsaddo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvumulo`. -/
theorem CtorSpec.eo_bvumulo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvumulo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvumulo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvumulo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvumulo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvumulo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvumulo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvumulo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsmulo`. -/
theorem CtorSpec.eo_bvsmulo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsmulo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsmulo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsmulo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsmulo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsmulo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsmulo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsmulo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvusubo`. -/
theorem CtorSpec.eo_bvusubo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvusubo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvusubo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvusubo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvusubo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvusubo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvusubo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvusubo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvssubo`. -/
theorem CtorSpec.eo_bvssubo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvssubo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvssubo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvssubo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvssubo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvssubo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvssubo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvssubo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsdivo`. -/
theorem CtorSpec.eo_bvsdivo.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsdivo args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsdivo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsdivo args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsdivo.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsdivo ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsdivo)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsdivo hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvultbv`. -/
theorem CtorSpec.eo_bvultbv.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvultbv args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvultbv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvultbv args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvultbv.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvultbv ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvultbv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvultbv hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvsltbv`. -/
theorem CtorSpec.eo_bvsltbv.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvsltbv args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsltbv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvsltbv args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvsltbv.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvsltbv ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvsltbv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvsltbv hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvredand`. -/
theorem CtorSpec.eo_bvredand.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvredand args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvredand)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvredand args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvredand.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvredand ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvredand)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvredand hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `bvredor`. -/
theorem CtorSpec.eo_bvredor.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_bvredor args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvredor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_bvredor args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_bvredor.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_bvredor ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.bvredor)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_bvredor hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@from_bools`. -/
theorem CtorSpec.eo__40from_5fbools.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40from_5fbools args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_from_bools)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40from_5fbools args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40from_5fbools.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40from_5fbools ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_from_bools)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40from_5fbools hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `RegLan`. -/
theorem CtorSpec.eo_RegLan.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_RegLan args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.RegLan)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_RegLan args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_RegLan.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_RegLan ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.RegLan)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_RegLan hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.len`. -/
theorem CtorSpec.eo_str_2elen.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2elen args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_len)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2elen args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2elen.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2elen ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_len)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2elen hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.++`. -/
theorem CtorSpec.eo_str_2e_2b_2b.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2e_2b_2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_concat)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2e_2b_2b args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2e_2b_2b.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2e_2b_2b ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_concat)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2e_2b_2b hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.substr`. -/
theorem CtorSpec.eo_str_2esubstr.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2esubstr args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_substr)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2esubstr args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2esubstr.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2esubstr ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_substr)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2esubstr hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.contains`. -/
theorem CtorSpec.eo_str_2econtains.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2econtains args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_contains)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2econtains args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2econtains.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2econtains ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_contains)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2econtains hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.replace`. -/
theorem CtorSpec.eo_str_2ereplace.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2ereplace args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2ereplace args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2ereplace.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2ereplace ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2ereplace hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.indexof`. -/
theorem CtorSpec.eo_str_2eindexof.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eindexof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_indexof)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eindexof args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eindexof.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eindexof ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_indexof)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eindexof hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.at`. -/
theorem CtorSpec.eo_str_2eat.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_at)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eat args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eat.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eat ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_at)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eat hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.prefixof`. -/
theorem CtorSpec.eo_str_2eprefixof.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eprefixof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_prefixof)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eprefixof args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eprefixof.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eprefixof ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_prefixof)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eprefixof hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.suffixof`. -/
theorem CtorSpec.eo_str_2esuffixof.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2esuffixof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_suffixof)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2esuffixof args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2esuffixof.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2esuffixof ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_suffixof)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2esuffixof hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.rev`. -/
theorem CtorSpec.eo_str_2erev.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2erev args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_rev)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2erev args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2erev.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2erev ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_rev)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2erev hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.update`. -/
theorem CtorSpec.eo_str_2eupdate.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eupdate args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_update)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eupdate args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eupdate.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eupdate ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_update)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eupdate hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.to_lower`. -/
theorem CtorSpec.eo_str_2eto_5flower.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eto_5flower args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_lower)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eto_5flower args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eto_5flower.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eto_5flower ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_lower)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eto_5flower hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.to_upper`. -/
theorem CtorSpec.eo_str_2eto_5fupper.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eto_5fupper args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_upper)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eto_5fupper args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eto_5fupper.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eto_5fupper ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_upper)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eto_5fupper hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.to_code`. -/
theorem CtorSpec.eo_str_2eto_5fcode.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eto_5fcode args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_code)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eto_5fcode args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eto_5fcode.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eto_5fcode ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_code)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eto_5fcode hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.from_code`. -/
theorem CtorSpec.eo_str_2efrom_5fcode.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2efrom_5fcode args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_from_code)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2efrom_5fcode args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2efrom_5fcode.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2efrom_5fcode ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_from_code)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2efrom_5fcode hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.is_digit`. -/
theorem CtorSpec.eo_str_2eis_5fdigit.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eis_5fdigit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_is_digit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eis_5fdigit args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eis_5fdigit.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eis_5fdigit ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_is_digit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eis_5fdigit hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.to_int`. -/
theorem CtorSpec.eo_str_2eto_5fint.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eto_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eto_5fint args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eto_5fint.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eto_5fint ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eto_5fint hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.from_int`. -/
theorem CtorSpec.eo_str_2efrom_5fint.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2efrom_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_from_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2efrom_5fint args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2efrom_5fint.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2efrom_5fint ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_from_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2efrom_5fint hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.<`. -/
theorem CtorSpec.eo_str_2e_3c.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2e_3c args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_lt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2e_3c args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2e_3c.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2e_3c ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_lt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2e_3c hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.<=`. -/
theorem CtorSpec.eo_str_2e_3c_3d.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2e_3c_3d args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_leq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2e_3c_3d args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2e_3c_3d.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2e_3c_3d ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_leq)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2e_3c_3d hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.replace_all`. -/
theorem CtorSpec.eo_str_2ereplace_5fall.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2ereplace_5fall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2ereplace_5fall args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2ereplace_5fall.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2ereplace_5fall ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2ereplace_5fall hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.replace_re`. -/
theorem CtorSpec.eo_str_2ereplace_5fre.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2ereplace_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2ereplace_5fre args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2ereplace_5fre.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2ereplace_5fre ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2ereplace_5fre hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.replace_re_all`. -/
theorem CtorSpec.eo_str_2ereplace_5fre_5fall.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2ereplace_5fre_5fall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace_re_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2ereplace_5fre_5fall args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2ereplace_5fre_5fall.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2ereplace_5fre_5fall ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_replace_re_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2ereplace_5fre_5fall hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.indexof_re`. -/
theorem CtorSpec.eo_str_2eindexof_5fre.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eindexof_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_indexof_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eindexof_5fre args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eindexof_5fre.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eindexof_5fre ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_indexof_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eindexof_5fre hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.allchar`. -/
theorem CtorSpec.eo_re_2eallchar.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2eallchar args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_allchar)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2eallchar args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2eallchar.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2eallchar ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_allchar)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2eallchar hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.none`. -/
theorem CtorSpec.eo_re_2enone.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2enone args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_none)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2enone args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2enone.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2enone ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_none)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2enone hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.all`. -/
theorem CtorSpec.eo_re_2eall.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2eall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2eall args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2eall.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2eall ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_all)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2eall hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.to_re`. -/
theorem CtorSpec.eo_str_2eto_5fre.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2eto_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2eto_5fre args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2eto_5fre.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2eto_5fre ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_to_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2eto_5fre hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.*`. -/
theorem CtorSpec.eo_re_2e_2a.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2e_2a args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_mult)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2e_2a args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2e_2a.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2e_2a ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_mult)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2e_2a hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.+`. -/
theorem CtorSpec.eo_re_2e_2b.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2e_2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_plus)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2e_2b args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2e_2b.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2e_2b ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_plus)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2e_2b hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.opt`. -/
theorem CtorSpec.eo_re_2eopt.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2eopt args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_opt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2eopt args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2eopt.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2eopt ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_opt)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2eopt hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.comp`. -/
theorem CtorSpec.eo_re_2ecomp.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2ecomp args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_comp)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2ecomp args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2ecomp.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2ecomp ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_comp)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2ecomp hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.range`. -/
theorem CtorSpec.eo_re_2erange.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2erange args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_range)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2erange args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2erange.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2erange ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_range)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2erange hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.++`. -/
theorem CtorSpec.eo_re_2e_2b_2b.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2e_2b_2b args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_concat)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2e_2b_2b args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2e_2b_2b.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2e_2b_2b ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_concat)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2e_2b_2b hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.inter`. -/
theorem CtorSpec.eo_re_2einter.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2einter args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_inter)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2einter args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2einter.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2einter ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_inter)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2einter hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.union`. -/
theorem CtorSpec.eo_re_2eunion.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2eunion args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_union)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2eunion args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2eunion.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2eunion ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_union)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2eunion hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `re.diff`. -/
theorem CtorSpec.eo_re_2ediff.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2ediff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2ediff args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_re_2ediff.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_re_2ediff ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.re_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_re_2ediff hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `str.in_re`. -/
theorem CtorSpec.eo_str_2ein_5fre.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_str_2ein_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_in_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_str_2ein_5fre args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_str_2ein_5fre.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_str_2ein_5fre ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.str_in_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_str_2ein_5fre hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `seq.unit`. -/
theorem CtorSpec.eo_seq_2eunit.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_seq_2eunit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.seq_unit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_seq_2eunit args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_seq_2eunit.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_seq_2eunit ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.seq_unit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_seq_2eunit hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `seq.nth`. -/
theorem CtorSpec.eo_seq_2enth.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_seq_2enth args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.seq_nth)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_seq_2enth args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_seq_2enth.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_seq_2enth ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.seq_nth)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_seq_2enth hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_deq_diff`. -/
theorem CtorSpec.eo__40strings_5fdeq_5fdiff.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5fdeq_5fdiff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_deq_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5fdeq_5fdiff args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5fdeq_5fdiff.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5fdeq_5fdiff ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_deq_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5fdeq_5fdiff hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_stoi_result`. -/
theorem CtorSpec.eo__40strings_5fstoi_5fresult.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5fstoi_5fresult args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_stoi_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5fstoi_5fresult args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5fstoi_5fresult.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5fstoi_5fresult ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_stoi_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5fstoi_5fresult hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_stoi_non_digit`. -/
theorem CtorSpec.eo__40strings_5fstoi_5fnon_5fdigit.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5fstoi_5fnon_5fdigit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_stoi_non_digit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5fstoi_5fnon_5fdigit args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5fstoi_5fnon_5fdigit.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5fstoi_5fnon_5fdigit ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_stoi_non_digit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5fstoi_5fnon_5fdigit hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_itos_result`. -/
theorem CtorSpec.eo__40strings_5fitos_5fresult.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5fitos_5fresult args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_itos_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5fitos_5fresult args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5fitos_5fresult.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5fitos_5fresult ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_itos_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5fitos_5fresult hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_num_occur`. -/
theorem CtorSpec.eo__40strings_5fnum_5foccur.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5fnum_5foccur args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_num_occur)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5fnum_5foccur args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5fnum_5foccur.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5fnum_5foccur ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_num_occur)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5fnum_5foccur hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_num_occur_re`. -/
theorem CtorSpec.eo__40strings_5fnum_5foccur_5fre.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5fnum_5foccur_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_num_occur_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5fnum_5foccur_5fre args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5fnum_5foccur_5fre.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5fnum_5foccur_5fre ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_num_occur_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5fnum_5foccur_5fre hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_occur_index`. -/
theorem CtorSpec.eo__40strings_5foccur_5findex.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5foccur_5findex args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_occur_index)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5foccur_5findex args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5foccur_5findex.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5foccur_5findex ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_occur_index)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5foccur_5findex hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_occur_index_re`. -/
theorem CtorSpec.eo__40strings_5foccur_5findex_5fre.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5foccur_5findex_5fre args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_occur_index_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5foccur_5findex_5fre args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5foccur_5findex_5fre.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5foccur_5findex_5fre ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_occur_index_re)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5foccur_5findex_5fre hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_replace_all_result`. -/
theorem CtorSpec.eo__40strings_5freplace_5fall_5fresult.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5freplace_5fall_5fresult args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_replace_all_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5freplace_5fall_5fresult args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5freplace_5fall_5fresult.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5freplace_5fall_5fresult ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_replace_all_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5freplace_5fall_5fresult hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@strings_replace_re_all_result`. -/
theorem CtorSpec.eo__40strings_5freplace_5fre_5fall_5fresult.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40strings_5freplace_5fre_5fall_5fresult args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_replace_re_all_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40strings_5freplace_5fre_5fall_5fresult args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40strings_5freplace_5fre_5fall_5fresult.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40strings_5freplace_5fre_5fall_5fresult ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_strings_replace_re_all_result)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40strings_5freplace_5fre_5fall_5fresult hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `UnitTuple`. -/
theorem CtorSpec.eo_UnitTuple.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_UnitTuple args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.UnitTuple)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_UnitTuple args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_UnitTuple.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_UnitTuple ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.UnitTuple)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_UnitTuple hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `Tuple`. -/
theorem CtorSpec.eo_Tuple.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Tuple args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Tuple)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Tuple args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_Tuple.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Tuple ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Tuple)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Tuple hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `tuple.unit`. -/
theorem CtorSpec.eo_tuple_2eunit.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_tuple_2eunit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.tuple_unit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_tuple_2eunit args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_tuple_2eunit.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_tuple_2eunit ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.tuple_unit)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_tuple_2eunit hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `tuple`. -/
theorem CtorSpec.eo_tuple.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_tuple args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.tuple)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_tuple args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_tuple.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_tuple ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.tuple)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_tuple hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `Set`. -/
theorem CtorSpec.eo_Set.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_Set args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Set)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_Set args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_Set.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_Set ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.Set)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_Set hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.singleton`. -/
theorem CtorSpec.eo_set_2esingleton.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2esingleton args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_singleton)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2esingleton args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2esingleton.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2esingleton ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_singleton)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2esingleton hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.union`. -/
theorem CtorSpec.eo_set_2eunion.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2eunion args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_union)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2eunion args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2eunion.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2eunion ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_union)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2eunion hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.inter`. -/
theorem CtorSpec.eo_set_2einter.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2einter args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_inter)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2einter args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2einter.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2einter ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_inter)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2einter hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.minus`. -/
theorem CtorSpec.eo_set_2eminus.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2eminus args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_minus)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2eminus args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2eminus.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2eminus ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_minus)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2eminus hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.member`. -/
theorem CtorSpec.eo_set_2emember.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2emember args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_member)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2emember args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2emember.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2emember ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_member)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2emember hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.subset`. -/
theorem CtorSpec.eo_set_2esubset.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2esubset args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_subset)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2esubset args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2esubset.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2esubset ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_subset)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2esubset hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.choose`. -/
theorem CtorSpec.eo_set_2echoose.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2echoose args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_choose)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2echoose args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2echoose.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2echoose ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_choose)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2echoose hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.is_empty`. -/
theorem CtorSpec.eo_set_2eis_5fempty.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2eis_5fempty args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_is_empty)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2eis_5fempty args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2eis_5fempty.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2eis_5fempty ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_is_empty)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2eis_5fempty hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.is_singleton`. -/
theorem CtorSpec.eo_set_2eis_5fsingleton.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2eis_5fsingleton args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_is_singleton)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2eis_5fsingleton args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2eis_5fsingleton.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2eis_5fsingleton ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_is_singleton)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2eis_5fsingleton hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `set.insert`. -/
theorem CtorSpec.eo_set_2einsert.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2einsert args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_insert)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2einsert args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_set_2einsert.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_set_2einsert ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.set_insert)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_set_2einsert hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@sets_deq_diff`. -/
theorem CtorSpec.eo__40sets_5fdeq_5fdiff.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40sets_5fdeq_5fdiff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_sets_deq_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40sets_5fdeq_5fdiff args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40sets_5fdeq_5fdiff.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40sets_5fdeq_5fdiff ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_sets_deq_diff)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40sets_5fdeq_5fdiff hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `/`. -/
theorem CtorSpec.eo__2f.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__2f args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.qdiv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__2f args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__2f.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__2f ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.qdiv)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__2f hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `/_total`. -/
theorem CtorSpec.eo__2f_5ftotal.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__2f_5ftotal args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.qdiv_total)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__2f_5ftotal args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__2f_5ftotal.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__2f_5ftotal ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.qdiv_total)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__2f_5ftotal hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@div_by_zero`. -/
theorem CtorSpec.eo__40div_5fby_5fzero.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40div_5fby_5fzero args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_div_by_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40div_5fby_5fzero args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40div_5fby_5fzero.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40div_5fby_5fzero ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at_div_by_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40div_5fby_5fzero hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@Monomial`. -/
theorem CtorSpec.eo__40_40Monomial.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40Monomial args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_Monomial)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40Monomial args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40_40Monomial.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40Monomial ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_Monomial)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40Monomial hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@mon`. -/
theorem CtorSpec.eo__40_40mon.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40mon args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_mon)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40mon args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40_40mon.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40mon ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_mon)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40mon hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@Polynomial`. -/
theorem CtorSpec.eo__40_40Polynomial.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40Polynomial args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_Polynomial)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40Polynomial args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40_40Polynomial.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40Polynomial ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_Polynomial)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40Polynomial hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@poly.zero`. -/
theorem CtorSpec.eo__40_40poly_2ezero.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40poly_2ezero args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_poly_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40poly_2ezero args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40_40poly_2ezero.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40poly_2ezero ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_poly_zero)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40poly_2ezero hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@poly`. -/
theorem CtorSpec.eo__40_40poly.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40poly args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_poly)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40poly args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40_40poly.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40poly ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_poly)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40poly hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `forall`. -/
theorem CtorSpec.eo_forall.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_forall args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.forall)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_forall args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_forall.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_forall ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.forall)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_forall hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `exists`. -/
theorem CtorSpec.eo_exists.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_exists args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.exists)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_exists args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_exists.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_exists ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.exists)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_exists hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `ubv_to_int`. -/
theorem CtorSpec.eo_ubv_5fto_5fint.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_ubv_5fto_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.ubv_to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_ubv_5fto_5fint args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_ubv_5fto_5fint.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_ubv_5fto_5fint ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.ubv_to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_ubv_5fto_5fint hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `sbv_to_int`. -/
theorem CtorSpec.eo_sbv_5fto_5fint.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_sbv_5fto_5fint args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.sbv_to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_sbv_5fto_5fint args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo_sbv_5fto_5fint.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo_sbv_5fto_5fint ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp.sbv_to_int)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo_sbv_5fto_5fint hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `@@aci_sorted`. -/
theorem CtorSpec.eo__40_40aci_5fsorted.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40_40aci_5fsorted args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_aci_sorted)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40_40aci_5fsorted args [] hinv h64 (.inl rfl)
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

theorem CtorSpec.eo__40_40aci_5fsorted.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__40_40aci_5fsorted ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UOp Eo.UserOp._at__at_aci_sorted)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__40_40aci_5fsorted hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

/-- The user operator `repeat`. -/
theorem CtorSpec.eo_repeat.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_repeat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.repeat x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.repeat x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_repeat args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.repeat x0 = Eo.Term.UOp1 Eo.UserOp1.repeat x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_repeat args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_repeat.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.repeat x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_repeat) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_repeat.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.repeat x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_repeat t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.repeat x0) ∧
      Store.destruct s schema.Constructor.eo_repeat t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_repeat (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_repeat hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `zero_extend`. -/
theorem CtorSpec.eo_zero_5fextend.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_zero_5fextend args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.zero_extend x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.zero_extend x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_zero_5fextend args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.zero_extend x0 = Eo.Term.UOp1 Eo.UserOp1.zero_extend x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_zero_5fextend args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_zero_5fextend.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.zero_extend x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_zero_5fextend) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_zero_5fextend.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.zero_extend x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_zero_5fextend t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.zero_extend x0) ∧
      Store.destruct s schema.Constructor.eo_zero_5fextend t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_zero_5fextend (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_zero_extend hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `sign_extend`. -/
theorem CtorSpec.eo_sign_5fextend.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_sign_5fextend args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.sign_extend x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.sign_extend x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_sign_5fextend args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.sign_extend x0 = Eo.Term.UOp1 Eo.UserOp1.sign_extend x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_sign_5fextend args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_sign_5fextend.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.sign_extend x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_sign_5fextend) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_sign_5fextend.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.sign_extend x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_sign_5fextend t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.sign_extend x0) ∧
      Store.destruct s schema.Constructor.eo_sign_5fextend t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_sign_5fextend (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_sign_extend hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `rotate_left`. -/
theorem CtorSpec.eo_rotate_5fleft.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_rotate_5fleft args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.rotate_left x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.rotate_left x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_rotate_5fleft args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.rotate_left x0 = Eo.Term.UOp1 Eo.UserOp1.rotate_left x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_rotate_5fleft args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_rotate_5fleft.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.rotate_left x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_rotate_5fleft) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_rotate_5fleft.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.rotate_left x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_rotate_5fleft t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.rotate_left x0) ∧
      Store.destruct s schema.Constructor.eo_rotate_5fleft t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_rotate_5fleft (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_rotate_left hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `rotate_right`. -/
theorem CtorSpec.eo_rotate_5fright.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_rotate_5fright args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.rotate_right x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.rotate_right x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_rotate_5fright args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.rotate_right x0 = Eo.Term.UOp1 Eo.UserOp1.rotate_right x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_rotate_5fright args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_rotate_5fright.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.rotate_right x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_rotate_5fright) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_rotate_5fright.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.rotate_right x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_rotate_5fright t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.rotate_right x0) ∧
      Store.destruct s schema.Constructor.eo_rotate_5fright t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_rotate_5fright (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_rotate_right hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `@bit`. -/
theorem CtorSpec.eo__40bit.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40bit args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1._at_bit x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1._at_bit x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo__40bit args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1._at_bit x0 = Eo.Term.UOp1 Eo.UserOp1._at_bit x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40bit args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo__40bit.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1._at_bit x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo__40bit) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo__40bit.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1._at_bit x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__40bit t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1._at_bit x0) ∧
      Store.destruct s schema.Constructor.eo__40bit t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__40bit (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1__at_bit hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `seq.empty`. -/
theorem CtorSpec.eo_seq_2eempty.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_seq_2eempty args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.seq_empty x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.seq_empty x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_seq_2eempty args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.seq_empty x0 = Eo.Term.UOp1 Eo.UserOp1.seq_empty x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_seq_2eempty args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_seq_2eempty.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.seq_empty x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_seq_2eempty) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_seq_2eempty.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.seq_empty x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_seq_2eempty t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.seq_empty x0) ∧
      Store.destruct s schema.Constructor.eo_seq_2eempty t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_seq_2eempty (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_seq_empty hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `re.^`. -/
theorem CtorSpec.eo_re_2e_5e.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2e_5e args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.re_exp x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.re_exp x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_re_2e_5e args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.re_exp x0 = Eo.Term.UOp1 Eo.UserOp1.re_exp x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2e_5e args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_re_2e_5e.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.re_exp x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_re_2e_5e) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_re_2e_5e.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.re_exp x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_re_2e_5e t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.re_exp x0) ∧
      Store.destruct s schema.Constructor.eo_re_2e_5e t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_re_2e_5e (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_re_exp hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `is`. -/
theorem CtorSpec.eo_is.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_is args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.is x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.is x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_is args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.is x0 = Eo.Term.UOp1 Eo.UserOp1.is x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_is args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_is.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.is x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_is) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_is.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.is x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_is t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.is x0) ∧
      Store.destruct s schema.Constructor.eo_is t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_is (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_is hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `update`. -/
theorem CtorSpec.eo_update.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_update args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.update x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.update x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_update args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.update x0 = Eo.Term.UOp1 Eo.UserOp1.update x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_update args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_update.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.update x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_update) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_update.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.update x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_update t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.update x0) ∧
      Store.destruct s schema.Constructor.eo_update t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_update (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_update hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `tuple.select`. -/
theorem CtorSpec.eo_tuple_2eselect.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_tuple_2eselect args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.tuple_select x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.tuple_select x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_tuple_2eselect args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.tuple_select x0 = Eo.Term.UOp1 Eo.UserOp1.tuple_select x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_tuple_2eselect args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_tuple_2eselect.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.tuple_select x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_tuple_2eselect) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_tuple_2eselect.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.tuple_select x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_tuple_2eselect t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.tuple_select x0) ∧
      Store.destruct s schema.Constructor.eo_tuple_2eselect t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_tuple_2eselect (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_tuple_select hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `tuple.update`. -/
theorem CtorSpec.eo_tuple_2eupdate.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_tuple_2eupdate args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.tuple_update x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.tuple_update x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_tuple_2eupdate args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.tuple_update x0 = Eo.Term.UOp1 Eo.UserOp1.tuple_update x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_tuple_2eupdate args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_tuple_2eupdate.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.tuple_update x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_tuple_2eupdate) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_tuple_2eupdate.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.tuple_update x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_tuple_2eupdate t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.tuple_update x0) ∧
      Store.destruct s schema.Constructor.eo_tuple_2eupdate t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_tuple_2eupdate (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_tuple_update hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `set.empty`. -/
theorem CtorSpec.eo_set_2eempty.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_set_2eempty args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.set_empty x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.set_empty x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_set_2eempty args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.set_empty x0 = Eo.Term.UOp1 Eo.UserOp1.set_empty x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_set_2eempty args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_set_2eempty.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.set_empty x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_set_2eempty) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_set_2eempty.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.set_empty x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_set_2eempty t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.set_empty x0) ∧
      Store.destruct s schema.Constructor.eo_set_2eempty t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_set_2eempty (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_set_empty hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `int_to_bv`. -/
theorem CtorSpec.eo_int_5fto_5fbv.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_int_5fto_5fbv args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop1 Eo.UserOp1.int_to_bv x0)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop1 Eo.UserOp1.int_to_bv x0 = Eo.Term.Stuck := by
      rcases hst with rfl <;> (unfold Eo.__eo_mk_uop1; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_int_5fto_5fbv args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (Or.inl rfl)
      (by rcases hst with rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop1 Eo.UserOp1.int_to_bv x0 = Eo.Term.UOp1 Eo.UserOp1.int_to_bv x0 := by
      simp [Eo.__eo_mk_uop1, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_int_5fto_5fbv args [Embedded.enc x0] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact h0.2

theorem CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp1 Eo.UserOp1.int_to_bv x0)) :
    x0 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_int_5fto_5fbv) (ts := [Embedded.enc x0])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]) (Or.inl rfl)
  refine ?_ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_int_5fto_5fbv.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term), x = Eo.Term.UOp1 Eo.UserOp1.int_to_bv x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo_int_5fto_5fbv t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term), x ≠ Eo.Term.UOp1 Eo.UserOp1.int_to_bv x0) ∧
      Store.destruct s schema.Constructor.eo_int_5fto_5fbv t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_int_5fto_5fbv (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_UOp1_int_to_bv hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop1]), hd⟩

/-- The user operator `extract`. -/
theorem CtorSpec.eo_extract.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_extract args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop2 Eo.UserOp2.extract x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop2 Eo.UserOp2.extract x0 x1 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl <;> (unfold Eo.__eo_mk_uop2; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_extract args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (Or.inl rfl)
      (by rcases hst with rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop2 Eo.UserOp2.extract x0 x1 = Eo.Term.UOp2 Eo.UserOp2.extract x0 x1 := by
      simp [Eo.__eo_mk_uop2, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_extract args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo_extract.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp2 Eo.UserOp2.extract x0 x1)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_extract) (ts := [Embedded.enc x0, Embedded.enc x1])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]) (Or.inl rfl)
  refine ⟨?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_extract.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term), x = Eo.Term.UOp2 Eo.UserOp2.extract x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo_extract t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term), x ≠ Eo.Term.UOp2 Eo.UserOp2.extract x0 x1) ∧
      Store.destruct s schema.Constructor.eo_extract t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_extract (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_UOp2_extract hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]), hd⟩

/-- The user operator `re.loop`. -/
theorem CtorSpec.eo_re_2eloop.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo_re_2eloop args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop2 Eo.UserOp2.re_loop x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop2 Eo.UserOp2.re_loop x0 x1 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl <;> (unfold Eo.__eo_mk_uop2; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo_re_2eloop args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (Or.inl rfl)
      (by rcases hst with rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop2 Eo.UserOp2.re_loop x0 x1 = Eo.Term.UOp2 Eo.UserOp2.re_loop x0 x1 := by
      simp [Eo.__eo_mk_uop2, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo_re_2eloop args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo_re_2eloop.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp2 Eo.UserOp2.re_loop x0 x1)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo_re_2eloop) (ts := [Embedded.enc x0, Embedded.enc x1])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]) (Or.inl rfl)
  refine ⟨?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo_re_2eloop.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term), x = Eo.Term.UOp2 Eo.UserOp2.re_loop x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo_re_2eloop t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term), x ≠ Eo.Term.UOp2 Eo.UserOp2.re_loop x0 x1) ∧
      Store.destruct s schema.Constructor.eo_re_2eloop t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo_re_2eloop (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_UOp2_re_loop hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]), hd⟩

/-- The user operator `@quantifiers_skolemize`. -/
theorem CtorSpec.eo__40quantifiers_5fskolemize.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40quantifiers_5fskolemize args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop2 Eo.UserOp2._at_quantifiers_skolemize x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop2 Eo.UserOp2._at_quantifiers_skolemize x0 x1 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl <;> (unfold Eo.__eo_mk_uop2; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo__40quantifiers_5fskolemize args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (Or.inl rfl)
      (by rcases hst with rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop2 Eo.UserOp2._at_quantifiers_skolemize x0 x1 = Eo.Term.UOp2 Eo.UserOp2._at_quantifiers_skolemize x0 x1 := by
      simp [Eo.__eo_mk_uop2, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40quantifiers_5fskolemize args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__40quantifiers_5fskolemize.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp2 Eo.UserOp2._at_quantifiers_skolemize x0 x1)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo__40quantifiers_5fskolemize) (ts := [Embedded.enc x0, Embedded.enc x1])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]) (Or.inl rfl)
  refine ⟨?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo__40quantifiers_5fskolemize.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term), x = Eo.Term.UOp2 Eo.UserOp2._at_quantifiers_skolemize x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__40quantifiers_5fskolemize t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term), x ≠ Eo.Term.UOp2 Eo.UserOp2._at_quantifiers_skolemize x0 x1) ∧
      Store.destruct s schema.Constructor.eo__40quantifiers_5fskolemize t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__40quantifiers_5fskolemize (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_UOp2__at_quantifiers_skolemize hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]), hd⟩

/-- The user operator `@const`. -/
theorem CtorSpec.eo__40const.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40const args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop2 Eo.UserOp2._at_const x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop2 Eo.UserOp2._at_const x0 x1 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl <;> (unfold Eo.__eo_mk_uop2; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo__40const args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (Or.inl rfl)
      (by rcases hst with rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop2 Eo.UserOp2._at_const x0 x1 = Eo.Term.UOp2 Eo.UserOp2._at_const x0 x1 := by
      simp [Eo.__eo_mk_uop2, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40const args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__40const.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp2 Eo.UserOp2._at_const x0 x1)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo__40const) (ts := [Embedded.enc x0, Embedded.enc x1])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]) (Or.inl rfl)
  refine ⟨?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo__40const.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term), x = Eo.Term.UOp2 Eo.UserOp2._at_const x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__40const t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term), x ≠ Eo.Term.UOp2 Eo.UserOp2._at_const x0 x1) ∧
      Store.destruct s schema.Constructor.eo__40const t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__40const (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_UOp2__at_const hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop2]), hd⟩

/-- The user operator `@re_unfold_pos_component`. -/
theorem CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term} {a2 : Term} {x2 : Eo.Term}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck ∨ x2 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl | rfl <;> (unfold Eo.__eo_mk_uop3; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (Or.inl rfl)
      (by rcases hst with rfl | rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2 = Eo.Term.UOp3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2 := by
      simp [Eo.__eo_mk_uop3, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop3] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term} {x2 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck ∧ x2 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent) (ts := [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop3]) (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term) (x2 : Eo.Term), x = Eo.Term.UOp3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term) (x2 : Eo.Term), x ≠ Eo.Term.UOp3 Eo.UserOp3._at_re_unfold_pos_component x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__40re_5funfold_5fpos_5fcomponent (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_Term_UOp3__at_re_unfold_pos_component hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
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
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop3]), hd⟩

/-- The user operator `@witness_string_length`. -/
theorem CtorSpec.eo__40witness_5fstring_5flength.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term} {a2 : Term} {x2 : Eo.Term}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__40witness_5fstring_5flength args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_uop3 Eo.UserOp3._at_witness_string_length x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck ∨ x2 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_uop3 Eo.UserOp3._at_witness_string_length x0 x1 x2 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl | rfl <;> (unfold Eo.__eo_mk_uop3; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo__40witness_5fstring_5flength args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (Or.inl rfl)
      (by rcases hst with rfl | rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_uop3 Eo.UserOp3._at_witness_string_length x0 x1 x2 = Eo.Term.UOp3 Eo.UserOp3._at_witness_string_length x0 x1 x2 := by
      simp [Eo.__eo_mk_uop3, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__40witness_5fstring_5flength args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop3] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__40witness_5fstring_5flength.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term} {x2 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.UOp3 Eo.UserOp3._at_witness_string_length x0 x1 x2)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck ∧ x2 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo__40witness_5fstring_5flength) (ts := [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop3]) (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo__40witness_5fstring_5flength.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term) (x2 : Eo.Term), x = Eo.Term.UOp3 Eo.UserOp3._at_witness_string_length x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__40witness_5fstring_5flength t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term) (x2 : Eo.Term), x ≠ Eo.Term.UOp3 Eo.UserOp3._at_witness_string_length x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__40witness_5fstring_5flength t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__40witness_5fstring_5flength (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_Term_UOp3__at_witness_string_length hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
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
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop3]), hd⟩

/-- `$eo_List`. -/
theorem CtorSpec.eo__24eo_5fList.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24eo_5fList args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.__eo_List)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24eo_5fList args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eo_5fList.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24eo_5fList ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.__eo_List)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24eo_5fList hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eo_5fList.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Eo.Term.__eo_List ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24eo_5fList t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Eo.Term.__eo_List) ∧
      Store.destruct s schema.Constructor.eo__24eo_5fList t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24eo_5fList (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_Term___eo_List hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$eo_List_nil`. -/
theorem CtorSpec.eo__24eo_5fList_5fnil.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24eo_5fList_5fnil args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.__eo_List_nil)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24eo_5fList_5fnil args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eo_5fList_5fnil.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24eo_5fList_5fnil ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.__eo_List_nil)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24eo_5fList_5fnil hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eo_5fList_5fnil.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Eo.Term.__eo_List_nil ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24eo_5fList_5fnil t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Eo.Term.__eo_List_nil) ∧
      Store.destruct s schema.Constructor.eo__24eo_5fList_5fnil t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24eo_5fList_5fnil (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_Term___eo_List_nil hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$eo_List_cons`. -/
theorem CtorSpec.eo__24eo_5fList_5fcons.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24eo_5fList_5fcons args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.__eo_List_cons)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24eo_5fList_5fcons args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eo_5fList_5fcons.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24eo_5fList_5fcons ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.__eo_List_cons)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24eo_5fList_5fcons hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24eo_5fList_5fcons.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Eo.Term.__eo_List_cons ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24eo_5fList_5fcons t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Eo.Term.__eo_List_cons) ∧
      Store.destruct s schema.Constructor.eo__24eo_5fList_5fcons t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24eo_5fList_5fcons (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_Term___eo_List_cons hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_Bool`. -/
theorem CtorSpec.eo__24emb_5fBool.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fBool args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.Bool)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fBool args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24emb_5fBool.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5fBool ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.Bool)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5fBool hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24emb_5fBool.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Eo.Term.Bool ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5fBool t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Eo.Term.Bool) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fBool t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fBool (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_Term_Bool hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_Type`. -/
theorem CtorSpec.eo__24emb_5fType.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fType args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.Type)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fType args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24emb_5fType.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5fType ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.Type)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5fType hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24emb_5fType.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Eo.Term.Type ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5fType t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Eo.Term.Type) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fType t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fType (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_Term_Type hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_FunType`. -/
theorem CtorSpec.eo__24emb_5fFunType.construct (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fFunType args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.FunType)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fFunType args [] hinv h64 (.inl rfl)
    (by rw [hargs]; exact HoldsList.nil) (fun _ h => by cases h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24emb_5fFunType.constant (s : Store) (hinv : s.Inv) (h64 : Platform64) :
    Store.constant s schema.Constructor.eo__24emb_5fFunType ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.FunType)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.constant_holds s schema.Constructor.eo__24emb_5fFunType hinv h64 (.inl rfl))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp [Embed.embedded_emb_Term, Embed.emb_Term]

theorem CtorSpec.eo__24emb_5fFunType.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (v : alloc.vec.Vec Term), x = Eo.Term.FunType ∧ v.val = [] ∧
      Store.destruct s schema.Constructor.eo__24emb_5fFunType t = ok (core.result.Result.Ok (some v), s)) ∨
    ((x ≠ Eo.Term.FunType) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fFunType t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fFunType (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨rfl, rfl⟩ := Embed.inv_Term_FunType hx h.2
    generalize hvl : v.val = l at hl
    cases hl
    exact Or.inl ⟨v, rfl, hvl, hd⟩
  · exact Or.inr ⟨fun he => hne []
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_Var`. -/
theorem CtorSpec.eo__24emb_5fVar.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fVar args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_mk_var x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  by_cases hst : x0 = Eo.Term.Stuck ∨ x1 = Eo.Term.Stuck
  · have hv : Eo.__eo_mk_var x0 x1 = Eo.Term.Stuck := by
      rcases hst with rfl | rfl <;> (unfold Eo.__eo_mk_var; split <;> simp_all)
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds_stuck s schema.Constructor.eo__24emb_5fVar args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inr rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (Or.inr rfl)
      (by rcases hst with rfl | rfl <;> simp [Embed.embedded_enc_Term, Embed.enc_Term]))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨by simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr, by simp [Embed.embedded_emb_Term, Embed.emb_Term]⟩
  · try simp only [not_or] at hst
    have hv : Eo.__eo_mk_var x0 x1 = Eo.Term.Var x0 x1 := by
      simp [Eo.__eo_mk_var, hst]
    rw [hv]
    apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fVar args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inr rfl)
      (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd ((enc_eq_stuck_iff _).mp h.symm) (by simp_all)))
    rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
    simp only [WP.uncurry'_pair] at hr ⊢
    refine ⟨hinv', hg, ?_⟩
    cases r with
    | Err e => trivial
    | Ok t =>
      refine ⟨?_, ?_⟩
      · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
      · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
        exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fVar.fields_ne_stuck {s : Store} {t : Term} {x0 : Eo.Term} {x1 : Eo.Term}
    (hinv : s.Inv) (h : Represents.rep s t (Eo.Term.Var x0 x1)) :
    x0 ≠ Eo.Term.Stuck ∧ x1 ≠ Eo.Term.Stuck := by
  have hns := TermValid.strict_parts (Store.Rep.valid' hinv h)
    (c := schema.Constructor.eo__24emb_5fVar) (ts := [Embedded.enc x0, Embedded.enc x1])
    (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) (Or.inr rfl)
  refine ⟨?_, ?_⟩ <;>
    (rintro rfl; exact hns Tree.stuck (by simp [Embed.embedded_enc_Term, Embed.enc_Term]) rfl)

theorem CtorSpec.eo__24emb_5fVar.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term), x = Eo.Term.Var x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fVar t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term), x ≠ Eo.Term.Var x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fVar t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fVar (.inr rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_Var hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_DatatypeType`. -/
theorem CtorSpec.eo__24emb_5fDatatypeType.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Eo.DatatypeDecl}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fDatatypeType args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.DatatypeType x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fDatatypeType args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fDatatypeType.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Eo.DatatypeDecl), x = Eo.Term.DatatypeType x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDatatypeType t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Eo.DatatypeDecl), x ≠ Eo.Term.DatatypeType x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDatatypeType t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fDatatypeType (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_DatatypeType hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_DatatypeTypeRef`. -/
theorem CtorSpec.eo__24emb_5fDatatypeTypeRef.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fDatatypeTypeRef args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.DatatypeTypeRef x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fDatatypeTypeRef args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact h0.2

theorem CtorSpec.eo__24emb_5fDatatypeTypeRef.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String), x = Eo.Term.DatatypeTypeRef x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDatatypeTypeRef t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String), x ≠ Eo.Term.DatatypeTypeRef x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDatatypeTypeRef t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fDatatypeTypeRef (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_DatatypeTypeRef hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_DtcAppType`. -/
theorem CtorSpec.eo__24emb_5fDtcAppType.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : Eo.Term} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fDtcAppType args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.DtcAppType x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fDtcAppType args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fDtcAppType.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : Eo.Term) (x1 : Eo.Term), x = Eo.Term.DtcAppType x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDtcAppType t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : Eo.Term) (x1 : Eo.Term), x ≠ Eo.Term.DtcAppType x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDtcAppType t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fDtcAppType (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_DtcAppType hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_DtCons`. -/
theorem CtorSpec.eo__24emb_5fDtCons.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Eo.DatatypeDecl} {a2 : Term} {x2 : SmtEval.native_Nat}
    (hargs : args.val = [a0, a1, a2]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fDtCons args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.DtCons x0 x1 x2)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fDtCons args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 HoldsList.nil)))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact ⟨h0.2, h1.2, h2.2⟩

theorem CtorSpec.eo__24emb_5fDtCons.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Eo.DatatypeDecl) (x2 : SmtEval.native_Nat), x = Eo.Term.DtCons x0 x1 x2 ∧ v.val = [f0, f1, f2] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDtCons t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Eo.DatatypeDecl) (x2 : SmtEval.native_Nat), x ≠ Eo.Term.DtCons x0 x1 x2) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDtCons t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fDtCons (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, rfl, rfl⟩ := Embed.inv_Term_DtCons hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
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
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_DtSel`. -/
theorem CtorSpec.eo__24emb_5fDtSel.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_String} {a1 : Term} {x1 : Eo.DatatypeDecl} {a2 : Term} {x2 : SmtEval.native_Nat} {a3 : Term} {x3 : SmtEval.native_Nat}
    (hargs : args.val = [a0, a1, a2, a3]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (h2 : Represents.rep s a2 x2) (h3 : Represents.rep s a3 x3) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fDtSel args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.DtSel x0 x1 x2 x3)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fDtSel args [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2, Embedded.enc x3] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 (HoldsList.cons _ _ _ _ h2.1 (HoldsList.cons _ _ _ _ h3.1 HoldsList.nil))))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact ⟨h0.2, h1.2, h2.2, h3.2⟩

theorem CtorSpec.eo__24emb_5fDtSel.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (f2 : Term) (f3 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_String) (x1 : Eo.DatatypeDecl) (x2 : SmtEval.native_Nat) (x3 : SmtEval.native_Nat), x = Eo.Term.DtSel x0 x1 x2 x3 ∧ v.val = [f0, f1, f2, f3] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧ Represents.rep s f2 x2 ∧ Represents.rep s f3 x3 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDtSel t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_String) (x1 : Eo.DatatypeDecl) (x2 : SmtEval.native_Nat) (x3 : SmtEval.native_Nat), x ≠ Eo.Term.DtSel x0 x1 x2 x3) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fDtSel t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fDtSel (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, x2, x3, rfl, rfl⟩ := Embed.inv_Term_DtSel hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1 with
        | cons f2 _ _ _ h2 hn2 =>
          cases hn2 with
          | cons f3 _ _ _ h3 hn3 =>
            cases hn3
            exact Or.inl ⟨f0, f1, f2, f3, v, x0, x1, x2, x3, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2.1⟩, ⟨h2, he.2.2.1⟩, ⟨h3, he.2.2.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 x2 x3 he => hne [Embedded.enc x0, Embedded.enc x1, Embedded.enc x2, Embedded.enc x3]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_USort`. -/
theorem CtorSpec.eo__24emb_5fUSort.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_Nat}
    (hargs : args.val = [a0]) (h0 : Represents.rep s a0 x0) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fUSort args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.USort x0)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fUSort args [Embedded.enc x0] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 HoldsList.nil)) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact h0.2

theorem CtorSpec.eo__24emb_5fUSort.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_Nat), x = Eo.Term.USort x0 ∧ v.val = [f0] ∧ Represents.rep s f0 x0 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fUSort t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_Nat), x ≠ Eo.Term.USort x0) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fUSort t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fUSort (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, rfl, rfl⟩ := Embed.inv_Term_USort hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0
      exact Or.inl ⟨f0, v, x0, rfl, hvl, ⟨h0, he⟩, hd⟩
  · exact Or.inr ⟨fun x0 he => hne [Embedded.enc x0]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩

/-- `$emb_UConst`. -/
theorem CtorSpec.eo__24emb_5fUConst.construct (s : Store) (args : Slice Term) {a0 : Term} {x0 : SmtEval.native_Nat} {a1 : Term} {x1 : Eo.Term}
    (hargs : args.val = [a0, a1]) (h0 : Represents.rep s a0 x0) (h1 : Represents.rep s a1 x1) (hinv : s.Inv) (h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fUConst args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.Term.UConst x0 x1)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_holds s schema.Constructor.eo__24emb_5fUConst args [Embedded.enc x0, Embedded.enc x1] hinv h64 (.inl rfl)
    (by rw [hargs]; exact (HoldsList.cons _ _ _ _ h0.1 (HoldsList.cons _ _ _ _ h1.1 HoldsList.nil))) (by rintro (h | h) <;> cases Result.ok_injective h))
  rintro ⟨r, s'⟩ ⟨hinv', hg, hr⟩
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hinv', hg, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    refine ⟨?_, ?_⟩
    · simpa [Embed.embedded_enc_Term, Embed.enc_Term] using hr
    · simp only [Embed.embedded_emb_Term, Embed.emb_Term]
      exact ⟨h0.2, h1.2⟩

theorem CtorSpec.eo__24emb_5fUConst.destruct {s : Store} {t : Term} {x : Eo.Term}
    (h : Represents.rep s t x) :
    (∃ (f0 : Term) (f1 : Term) (v : alloc.vec.Vec Term) (x0 : SmtEval.native_Nat) (x1 : Eo.Term), x = Eo.Term.UConst x0 x1 ∧ v.val = [f0, f1] ∧ Represents.rep s f0 x0 ∧ Represents.rep s f1 x1 ∧
      Store.destruct s schema.Constructor.eo__24emb_5fUConst t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ (x0 : SmtEval.native_Nat) (x1 : Eo.Term), x ≠ Eo.Term.UConst x0 x1) ∧
      Store.destruct s schema.Constructor.eo__24emb_5fUConst t = ok (core.result.Result.Ok none, s)) := by
  rcases Store.destruct_holds schema.Constructor.eo__24emb_5fUConst (.inl rfl) h.1 with
    ⟨v, xs, hx, hl, hd⟩ | ⟨hne, hd⟩
  · obtain ⟨x0, x1, rfl, rfl⟩ := Embed.inv_Term_UConst hx h.2
    have he := h.2
    simp only [Embed.embedded_emb_Term, Embed.emb_Term] at he
    generalize hvl : v.val = l at hl
    cases hl with
    | cons f0 _ _ _ h0 hn0 =>
      cases hn0 with
      | cons f1 _ _ _ h1 hn1 =>
        cases hn1
        exact Or.inl ⟨f0, f1, v, x0, x1, rfl, hvl, ⟨h0, he.1⟩, ⟨h1, he.2⟩, hd⟩
  · exact Or.inr ⟨fun x0 x1 he => hne [Embedded.enc x0, Embedded.enc x1]
      (by subst he; simp [Embed.embedded_enc_Term, Embed.enc_Term]), hd⟩


end pathos_compiled_checker
