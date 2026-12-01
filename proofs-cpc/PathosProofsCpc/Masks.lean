module
public import PathosProofs.TopArgs
import all Cpc.Logos
public import Cpc.TranslationChecks
import all Cpc.TranslationChecks

/-!
# The masks of CPC's rules (CPC only)

What `PathosProofs.TopCore` needs of the calculus's rules: that every rule
is stored as a node of its constructor with no fields (`enc_CRule_ctor`),
and how the Rust's tables of masks meet logos's `cmdTranslationOk`
(`rule_mask`). CpcMini's are `proofs/PathosProofs/Masks.lean`, where no rule
has a mask; scripts/proofs-instance writes, for CPC, a `PathosProofs.Masks`
that imports this module instead.

32 rules of CPC have a mask (`Cpc/TranslationChecks.lean`, `cmdTranslationOk`):
the Rust checks each argument as its kind asks (`ArgKind`, `mask_len`,
`mask_kind`). `mask_agrees` checks the tables against logos's, rule by rule
(617 rules, by evaluation: seconds); `rule_mask` turns it into `RuleMask`,
through what each of logos's kinds asks (`ArgTranslationKind`), which is
what `KindOk` asks of the Rust's.
-/

@[expose] public section

set_option linter.internalConstructors false

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- logos's argument kinds as the Rust's. -/
def toRust : ArgTranslationKind → ArgKind
  | .term => .Term
  | .list => .List
  | .type => .«Type»
  | .wfTerm => .WfTerm
  | .wfElem => .WfElem

/-- The Rust's tables of masks say of a rule what logos's
`cmdTranslationOk` says of a step of it. -/
def MaskAgrees (r : Eo.CRule) : Prop :=
  (generated.part12.Store.mask_len (ruleCtor r) = ok none ∧
      ∀ args p, cmdTranslationOk (Eo.CCmd.step r args p) = cArgListTranslationOk args) ∨
  (∃ ks : List ArgTranslationKind,
      (∀ args p, cmdTranslationOk (Eo.CCmd.step r args p) = cArgListTranslationOkMask ks args) ∧
      (∃ len : Std.Usize, generated.part12.Store.mask_len (ruleCtor r) = ok (some len) ∧
        len.val = ks.length) ∧
      ∀ i : Std.Usize, generated.part12.Store.mask_kind (ruleCtor r) i =
        ok ((ks[i.val]?).map toRust))

/-- The tables agree with logos's, for every rule: by evaluation, rule by
rule (the kind of the `i`-th argument by cases of `i`, up to the longest
mask, 6). -/
theorem mask_agrees (r : Eo.CRule) : MaskAgrees r := by
  cases r <;> first
    | exact Or.inl ⟨rfl, fun _ _ => rfl⟩
    | refine Or.inr ⟨_, fun _ _ => rfl, ⟨_, rfl, by simp⟩, fun i => ?_⟩
      obtain ⟨⟨⟨n, hn⟩⟩⟩ := i
      rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- Every rule is stored as a node of its constructor, with no fields. -/
theorem enc_CRule_ctor (r : Eo.CRule) : Embed.enc_CRule r = Tree.node (ruleCtor r) [] := by
  cases r <;> rfl

/-- A list whose elements translate, as the Rust checks it, is one as logos
asks. -/
theorem listTranslates_eoList (t : Eo.Term) :
    ListTranslates t → EoListAllHaveSmtTranslation t := by
  fun_induction ListTranslates t with
  | case1 => intro _; trivial
  | case2 x ts ih => intro h; exact ⟨h.1, ih h.2⟩
  | case3 => intro h; exact h.elim

/-- What a kind asks, as the Rust checks it, is what logos's asks. -/
theorem kindOk_toRust (k : ArgTranslationKind) (t : Eo.Term) :
    KindOk (toRust k) t → argTranslationOkMasked k t := by
  cases k
  · exact id
  · exact listTranslates_eoList t
  · exact id
  · exact id
  · exact id

/-- A mask's kinds, as the Rust checks them, are what logos's mask asks. -/
theorem kindsOk_toRust (ks : List ArgTranslationKind) (xs : Eo.CArgList) :
    KindsOk (ks.map toRust) xs → cArgListTranslationOkMask ks xs := by
  induction ks generalizing xs with
  | nil => cases xs <;> simp [KindsOk, cArgListTranslationOkMask]
  | cons k ks ih =>
    cases xs with
    | nil => simp [KindsOk]
    | cons a as_ =>
      intro h
      exact ⟨kindOk_toRust k a h.1, ih as_ h.2⟩

/-- How the masks of CPC's rules meet logos's side condition. -/
theorem rule_mask (r : Eo.CRule) : RuleMask r := by
  rcases mask_agrees r with ⟨h1, h2⟩ | ⟨ks, hcmd, ⟨len, hlen, hl⟩, hkind⟩
  · exact Or.inl ⟨h1, fun xs p h => by rw [h2]; exact h⟩
  · refine Or.inr ⟨ks.map toRust, len, hlen, by simp [hl], fun i => ?_, fun xs p h => ?_⟩
    · rw [hkind i, List.getElem?_map]
    · rw [hcmd]
      exact kindsOk_toRust ks xs h

end pathos_compiled_checker
