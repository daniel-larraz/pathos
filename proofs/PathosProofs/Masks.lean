module
public import PathosProofs.TopArgs
import all CpcMini.Logos
import all CpcMini.TranslationChecks

/-!
# The masks of CpcMini's rules

`RuleMask` of every rule, and that every rule is stored as a node of its
constructor with no fields, for `PathosProofs.TopCore`. No rule of CpcMini
has a mask: the Rust's `mask_len` is `None` for every rule, and logos's
`cmdTranslationOk` asks of a step's arguments that each translate.

This module is CpcMini's: scripts/proofs-instance writes, for the full CPC,
one that imports `PathosProofsCpc.Masks`, whose rules have masks.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- Every rule is stored as a node of its constructor, with no fields. -/
theorem enc_CRule_ctor (r : Eo.CRule) : Embed.enc_CRule r = Tree.node (ruleCtor r) [] := by
  cases r <;> rfl

/-- No rule of CpcMini has a mask. -/
theorem rule_mask (r : Eo.CRule) : RuleMask r :=
  Or.inl ⟨rfl, fun _ _ h => h⟩

end pathos_compiled_checker
