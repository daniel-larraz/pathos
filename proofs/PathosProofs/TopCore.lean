module
public import PathosProofs.Masks
import all CpcMini.Logos
import all CpcMini.TranslationChecks

/-!
# What `check_proof_inner` establishes

If the compiled checker's `check_proof_inner` says `Correct` on handles of
the assumptions `F` and the proof `pf`, then the three hypotheses of
logos's `correct___eo_is_refutation` hold: `TranslatableAssumptionList F`,
`CmdListTranslationOk pf` and `eo_is_refutation F pf`
(`check_proof_inner_spec`). `PathosProofs.Top` composes it with logos's
theorem.

- the refutation (`check_refutation_inner`) is `$eo_checker_is_refutation`,
  whose spec is generated;
- the assumptions translate (`arguments_translate` with no rule,
  `PathosProofs.TopArgs`);
- every command meets logos's side condition (the loop over the
  commands): an `assume_push` formula translates, a step's arguments meet
  its rule's mask (`RuleMask`, which `PathosProofs.Masks` proves of every
  rule of the calculus), nothing is asked of the others.

Kept apart from `PathosProofs.Top` so that it does not import logos's
soundness proof (`*.Proofs.Checker`, which for the full CPC is every rule's
proof).
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- What the generated proofs give of `$eo_checker_is_refutation`: the
`Spec` rust-meta writes for it, word for word, so that once the program is
proved `fun n => (specs n).eo__24eo_5fchecker_5fis_5frefutation` is this. -/
def CheckerIsRefutationSpec (n : Nat) : Prop :=
  ∀ (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _), s.Inv → Platform64 → s.remaining ≤ n →
    Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
    generated.part0.eo__24eo_5fchecker_5fis_5frefutation s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_checker_is_refutation x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div

/-- The refutation: `true` only where logos's checker says so. -/
theorem check_refutation_inner_spec (hchk : ∀ n, CheckerIsRefutationSpec n)
    (s : Store) (hinv : s.Inv) (h64 : Platform64) (a c : Term)
    (F : Eo.CArgList) (pf : Eo.CCmdList)
    (hF : Represents.rep s a F) (hpf : Represents.rep s c pf) :
    generated.part0.Store.check_refutation_inner s a c ⦃ r s' => s'.Inv ∧ s.nodes.val <+: s'.nodes.val ∧
      match r with
      | core.result.Result.Ok b => b = true → Eo.eo_is_refutation F pf
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.check_refutation_inner
  have hinv0 := hinv.with_calls 0#u64
  step with hchk _ { s with calls := 0#u64 } a c F pf hinv0 h64 le_rfl hF hpf
    as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨hinv1, hg1.nodes⟩
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
    rw [Store.is_native_true_rep hr]
    simp only [Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
    refine ⟨hinv1, hg1.nodes, fun h => ?_⟩
    exact Eo.eo_is_refutation.intro F pf h

/-- A handle of a rule is a node of the rule's constructor. -/
theorem rule_node {s : Store} {t : Term} {x : Eo.CRule} (h : Represents.rep s t x) :
    ∃ v, s.nodes.val[t.val]! = TermData.Node (ruleCtor x) v := by
  obtain ⟨hh, _⟩ := h
  change Holds s.nodes.val t.val (Embed.enc_CRule x) at hh
  rw [enc_CRule_ctor] at hh
  cases hh with
  | node _ _ v _ _ hd _ => exact ⟨v, hd⟩

/-- The loop over the commands: `Correct` only where every command meets
logos's side condition. -/
theorem check_proof_inner_loop_spec (h64 : Platform64) :
    ∀ (s : Store) (list : Term) (pf : Eo.CCmdList), s.Inv → Represents.rep s list pf →
      generated.part0.Store.check_proof_inner_loop s list ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok v => v = Verdict.Correct → CmdListTranslationOk pf
        | core.result.Result.Err _ => True ⦄div := by
  apply generated.part0.Store.check_proof_inner_loop.fixpoint_induct
    (motive := fun loop => ∀ (s : Store) (list : Term) (pf : Eo.CCmdList), s.Inv →
      Represents.rep s list pf →
      loop s list ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok v => v = Verdict.Correct → CmdListTranslationOk pf
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih s list pf hinv hpf
    simp only
    obtain ⟨bn, hbn, hiffn⟩ := Store.is_node_holds schema.Constructor.eo__24emb_5fcmdl_2enil hpf.1
    rw [hbn]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases pf with
    | nil =>
      have : bn = true := hiffn.mpr ⟨[], rfl⟩
      simp only [this, ite_true, WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv, Store.Grows.refl s, fun _ => CmdListTranslationOk.nil⟩
    | cons cmd rest =>
      have hbf : bn = false := by
        cases bn
        · rfl
        · obtain ⟨ys, hys⟩ := hiffn.mp rfl; cases hys
      simp only [hbf, Bool.false_eq_true, ite_false]
      obtain ⟨hh, hemb⟩ := hpf
      obtain ⟨v, hv, hl, _⟩ := Store.node_fields_holds hh
      rw [hv]
      simp only [Std.bind_ok]
      generalize hvv : v.val = l at hl
      cases hl with
      | cons a _ _ _ ha hl =>
        cases hl with
        | cons b _ _ _ hb hl =>
          cases hl with
          | nil =>
            obtain ⟨ecmd, erest⟩ := hemb
            step as ⟨a', ha'⟩
            have hav : a' = a := by rw [ha']; simp [hvv]
            subst hav
            -- the rest of the list, from a store that grew
            have hnext : ∀ (s1 : Store), s1.Inv → s.Grows s1 → cmdTranslationOk cmd →
                (do
                  let list1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Term) v 1#usize
                  loop s1 list1) ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
                  match r with
                  | core.result.Result.Ok v => v = Verdict.Correct →
                      CmdListTranslationOk (Eo.CCmdList.cons cmd rest)
                  | core.result.Result.Err _ => True ⦄div := by
              intro s1 hinv1 hg1 hok
              step as ⟨b', hb'⟩
              have hbv : b' = b := by rw [hb']; simp [hvv]
              subst hbv
              apply WP.dspec_mono (ih s1 b' rest hinv1 (Represents.grows ⟨hb, erest⟩ hg1))
              rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
              refine ⟨hinv3, hg1.trans hg3, ?_⟩
              cases r3 with
              | Ok v3 => exact fun h3 => CmdListTranslationOk.cons _ _ hok (hr3 h3)
              | Err _ => trivial
            have hcmd : Holds s.nodes.val a'.val (Embed.enc_CCmd cmd) := ha
            cases cmd with
            | assume_push A =>
              simp only [Embed.enc_CCmd] at hcmd
              obtain ⟨w, hw, hwl, _⟩ := Store.node_fields_holds hcmd
              rw [hw]
              simp only [Std.bind_ok]
              generalize hww : w.val = lw at hwl
              cases hwl with
              | cons f _ _ _ hf hwl =>
                cases hwl with
                | nil =>
                  step as ⟨f', hf'⟩
                  have hfv : f' = f := by rw [hf']; simp [hww]
                  subst hfv
                  step with has_translation_spec s hinv h64 f' A ⟨hf, ecmd⟩
                    as ⟨r2, s1, hinv1, hg1, hr2⟩
                  cases r2 with
                  | Err e =>
                    simp [
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                    exact ⟨hinv1, hg1⟩
                  | Ok b2 =>
                    simp only [Std.bind_ok] at hr2 ⊢
                    split
                    · rename_i hb2
                      exact hnext s1 hinv1 hg1 (hr2 hb2)
                    · simp only [WP.dspec_ok, WP.uncurry'_pair]
                      exact ⟨hinv1, hg1, fun h => by cases h⟩
            | step r args prem =>
              simp only [Embed.enc_CCmd] at hcmd
              rw [Store.node_fields_other hcmd (by decide)]
              simp only [Std.bind_ok]
              obtain ⟨w, hw, hwl, _⟩ := Store.node_fields_holds hcmd
              rw [hw]
              simp only [Std.bind_ok]
              obtain ⟨er, eargs, _⟩ := ecmd
              generalize hww : w.val = lw at hwl
              cases hwl with
              | cons f _ _ _ hf hwl =>
                cases hwl with
                | cons g _ _ _ hg hwl =>
                  step as ⟨f', hf'⟩
                  have hfv : f' = f := by rw [hf']; simp [hww]
                  subst hfv
                  obtain ⟨rv, hrd⟩ := rule_node (s := s) (t := f') (x := r) ⟨hf, er⟩
                  rw [Store.view_eq, ite_eq_left hf.lt]
                  simp only [hrd, Std.bind_ok]
                  step as ⟨g', hg'⟩
                  have hgv : g' = g := by rw [hg']; simp [hww]
                  subst hgv
                  step with arguments_translate_rule_spec h64 s hinv g' r (rule_mask r) args
                    ⟨hg, eargs⟩
                    as ⟨r2, s1, hinv1, hg1, hr2⟩
                  cases r2 with
                  | Err e =>
                    simp [
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                    exact ⟨hinv1, hg1⟩
                  | Ok b2 =>
                    simp only [Std.bind_ok] at hr2 ⊢
                    split
                    · rename_i hb2
                      exact hnext s1 hinv1 hg1 (hr2 hb2 prem)
                    · simp only [WP.dspec_ok, WP.uncurry'_pair]
                      exact ⟨hinv1, hg1, fun h => by cases h⟩
            | check_proven A =>
              simp only [Embed.enc_CCmd] at hcmd
              rw [Store.node_fields_other hcmd (by decide)]
              simp only [Std.bind_ok]
              rw [Store.node_fields_other hcmd (by decide)]
              simp only [Std.bind_ok]
              exact hnext s hinv (Store.Grows.refl s) trivial
            | step_pop r args prem =>
              simp only [Embed.enc_CCmd] at hcmd
              rw [Store.node_fields_other hcmd (by decide)]
              simp only [Std.bind_ok]
              rw [Store.node_fields_other hcmd (by decide)]
              simp only [Std.bind_ok]
              exact hnext s hinv (Store.Grows.refl s) trivial

/-! ## The entry and the theorem -/

/-- `check_proof_inner`: `Correct` only where logos's checker says the
proof refutes the assumptions, and both of logos's side conditions hold. -/
theorem check_proof_inner_spec (hchk : ∀ n, CheckerIsRefutationSpec n)
    (s : Store) (hinv : s.Inv) (h64 : Platform64) (a c : Term)
    (F : Eo.CArgList) (pf : Eo.CCmdList)
    (hF : Represents.rep s a F) (hpf : Represents.rep s c pf) :
    generated.part0.Store.check_proof_inner s a c ⦃ r _s' =>
      match r with
      | core.result.Result.Ok v => v = Verdict.Correct →
          TranslatableAssumptionList F ∧ CmdListTranslationOk pf ∧ Eo.eo_is_refutation F pf
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.check_proof_inner
  step with check_refutation_inner_spec hchk s hinv h64 a c F pf hF hpf
    as ⟨r, s1, hinv1, hpre1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
    split
    · rename_i hb
      have hF1 : Represents.rep s1 a F := Rep.mono hpre1 hF
      have hpf1 : Represents.rep s1 c pf := Rep.mono hpre1 hpf
      step with arguments_translate_spec h64 s1 hinv1 a F hF1 as ⟨r2, s2, hinv2, hg2, hr2⟩
      cases r2 with
      | Err e =>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok b2 =>
        simp only [Std.bind_ok] at hr2 ⊢
        split
        · rename_i hb2
          apply WP.dspec_mono (check_proof_inner_loop_spec h64 s2 c pf hinv2
            (Represents.grows hpf1 hg2))
          rintro ⟨r3, s3⟩ ⟨_, _, hr3⟩
          cases r3 with
          | Ok v => exact fun hv => ⟨hr2 hb2, hr3 hv, hr hb⟩
          | Err _ => trivial
        · simp
    · simp

end pathos_compiled_checker
