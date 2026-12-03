module
public import MiniProofs
import all CpcMini.Logos
public import CpcMini.TranslationChecks
import all CpcMini.TranslationChecks
public import MiniCmdTranslation
import all MiniCmdTranslation
public import PathosProofs.Tactic

/-!
# What `check_proof_inner` establishes

If the compiled checker's `check_proof_inner` says `Correct` on handles of
the assumptions `F` and the proof `pf`, then the three hypotheses of
logos's `correct___eo_is_refutation` hold: `TranslatableAssumptionList F`,
`CmdListTranslationOk pf` and `eo_is_refutation F pf`
(`check_proof_inner_spec`). `PathosProofs.Top` composes it with logos's
theorem.

`check_proof_inner` runs two generated programs, whose specs are generated:
- the refutation (`check_refutation_inner`) is `$eo_checker_is_refutation`;
- the translation side conditions (`translatable`) are
  `$eo_translatable_proof` (cvc5/ethos#302: compiled from
  `plugins/model_smt/translation_checks.eo` like the rest of the checker,
  with what each rule asks of its arguments said by the semantics). Its
  result being `true` gives logos's two side conditions
  (`translatable_proof_true`): for the full CPC, logos defines
  `cmdTranslationOk c` as `__eo_translatable_cmd c = true`
  (`Cpc/TranslationChecks.lean`, over its generated `Cpc/CmdTranslation.lean`);
  for CpcMini, whose `CmdTranslation.lean` logos leaves empty, the checks'
  Lean is `MiniCmdTranslation` (written by scripts/generate-mini), and
  logos's `cmdTranslationOk` asks of a step's arguments that each translate,
  which is what those checks ask of every rule of CpcMini.

Kept apart from `PathosProofs.Top` so that it does not import logos's
soundness proof (`*.Proofs.Checker`, which for the full CPC is every rule's
proof).
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- `is_native_true` of a handle of a native Boolean: the Boolean. -/
theorem Store.is_native_true_rep {s : Store} {t : Term} {b : Bool} (h : Represents.rep s t b) :
    Store.is_native_true s t = ok (core.result.Result.Ok b) := by
  unfold Store.is_native_true
  rcases Store.boolean_value_native h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    simp [hb, core.result.Result.Insts.CoreOpsTry.branch]

/-! ## The refutation -/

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

/-! ## The translation side conditions -/

/-- What the generated proofs give of `$eo_translatable_proof`, word for
word as rust-meta writes it: once the program is proved,
`fun n => (specs n).eo__24eo_5ftranslatable_5fproof` is this. -/
def TranslatableProofSpec (n : Nat) : Prop :=
  ∀ (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _), s.Inv → Platform64 → s.remaining ≤ n →
    Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
    generated.part0.eo__24eo_5ftranslatable_5fproof s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_proof x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div

/-- `translatable`: `true` only where `$eo_translatable_proof` is. -/
theorem translatable_spec (htr : ∀ n, TranslatableProofSpec n)
    (s : Store) (hinv : s.Inv) (h64 : Platform64) (a c : Term)
    (F : Eo.CArgList) (pf : Eo.CCmdList)
    (hF : Represents.rep s a F) (hpf : Represents.rep s c pf) :
    generated.part0.Store.translatable s a c ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok b => b = true → __eo_translatable_proof F pf = true
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.translatable
  step with htr _ s a c F pf hinv h64 le_rfl hF hpf as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨hinv1, hg1⟩
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
    rw [Store.is_native_true_rep hr]
    simp only [Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
    exact ⟨hinv1, hg1, id⟩

/-- A term whose check is `true` has a translation. -/
theorem translatable_term_true (t : Eo.Term) (h : __eo_translatable_term t = true) :
    eoHasSmtTranslation t := by
  revert h
  show __eo_translatable_smt_type (Smtm.__smtx_typeof (__eo_to_smt t)) = true →
    Smtm.__smtx_typeof (__eo_to_smt t) ≠ Smtm.SmtType.None
  generalize Smtm.__smtx_typeof (__eo_to_smt t) = T
  cases T <;> simp [__eo_translatable_smt_type]

/-- The walk over the arguments: `true` only from `true`, and where each
argument translates. -/
theorem translatable_args_from_true (b : Bool) (args : Eo.CArgList)
    (h : __eo_translatable_args_from b args = true) : b = true ∧ cArgListTranslationOk args := by
  induction args generalizing b with
  | nil => exact ⟨h, trivial⟩
  | cons a args ih =>
    obtain ⟨hb, hargs⟩ := ih _ h
    cases b <;> cases ha : __eo_translatable_term a <;>
      simp_all [SmtEval.native_ite, cArgListTranslationOk, translatable_term_true]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A command whose check is `true` meets logos's side condition. For the
full CPC that is the definition of `cmdTranslationOk` (`exact h`); for
CpcMini, whose rules ask only that their arguments translate, it is by
cases. One source states it for both, so in each calculus one of the two
alternatives is not the one that closes the goal, which the linters of
unused and unreachable tactics report. -/
theorem translatable_cmd_true (c : Eo.CCmd) (h : __eo_translatable_cmd c = true) :
    cmdTranslationOk c := by
  first
    | exact h
    | cases c with
      | assume_push A => exact translatable_term_true A h
      | step r args prem =>
        exact (translatable_args_from_true true args h).2
      | check_proven A => trivial
      | step_pop r args prem => trivial

/-- The walk over the commands: `true` only from `true`, and where every
command meets logos's side condition. -/
theorem translatable_cmd_list_from_true (b : Bool) (cs : Eo.CCmdList)
    (h : __eo_translatable_cmd_list_from b cs = true) : b = true ∧ CmdListTranslationOk cs := by
  induction cs generalizing b with
  | nil => exact ⟨h, CmdListTranslationOk.nil⟩
  | cons c cs ih =>
    obtain ⟨hb, hcs⟩ := ih _ h
    cases b <;> cases hc : __eo_translatable_cmd c <;> simp_all [SmtEval.native_ite]
    exact CmdListTranslationOk.cons _ _ (translatable_cmd_true c hc) hcs

/-- **The checks are logos's side conditions**: `$eo_translatable_proof`
being `true` gives the two side conditions of `correct___eo_is_refutation`. -/
theorem translatable_proof_true (F : Eo.CArgList) (pf : Eo.CCmdList)
    (h : __eo_translatable_proof F pf = true) :
    TranslatableAssumptionList F ∧ CmdListTranslationOk pf := by
  unfold __eo_translatable_proof __eo_translatable_args __eo_translatable_cmd_list at h
  cases ha : __eo_translatable_args_from true F <;> simp_all [SmtEval.native_ite]
  exact ⟨(translatable_args_from_true true F ha).2, (translatable_cmd_list_from_true true pf h).2⟩

/-! ## The entry -/

/-- `check_proof_inner`: `Correct` only where logos's checker says the
proof refutes the assumptions, and both of logos's side conditions hold. -/
theorem check_proof_inner_spec (hchk : ∀ n, CheckerIsRefutationSpec n)
    (htr : ∀ n, TranslatableProofSpec n)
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
      step with translatable_spec htr s1 hinv1 h64 a c F pf hF1 hpf1 as ⟨r2, s2, _, _, hr2⟩
      cases r2 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok b2 =>
        simp only [Std.bind_ok] at hr2 ⊢
        split
        · rename_i hb2
          simp only [WP.dspec_ok, WP.uncurry'_pair]
          intro _
          obtain ⟨hT, hC⟩ := translatable_proof_true F pf (hr2 hb2)
          exact ⟨hT, hC, hr hb⟩
        · simp
    · simp

end pathos_compiled_checker
