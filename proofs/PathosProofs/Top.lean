module
public import PathosProofs.TopCore
public import CpcMini.Proofs.Checker

/-!
# The top-level theorem

If the compiled checker says `Correct` on handles of the assumptions `F`
and the proof `pf`, then `F` is unsatisfiable, as logos defines it:
`check_proof_correct`, which composes `check_proof_inner_spec`
(`PathosProofs.TopCore`: the three hypotheses of logos's theorem) with
logos's `correct___eo_is_refutation` (`CpcMini/Proofs/Checker.lean`; for the
full CPC, `Cpc/Proofs/Checker.lean`, through scripts/proofs-instance).

This is the one module that imports logos's soundness proof, which for the
full CPC is the proof of every rule.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- The top-level theorem, from any proofs of the specs of
`$eo_checker_is_refutation` (`hchk`) and `$eo_translatable_proof` (`htr`);
`check_proof_correct` below is it with the generated ones. -/
theorem check_proof_correct_of_spec (hchk : ∀ n, CheckerIsRefutationSpec n)
    (htr : ∀ n, TranslatableProofSpec n)
    (s : Store) (hinv : s.Inv) (h64 : Platform64) (a c : Term)
    (F : Eo.CArgList) (pf : Eo.CCmdList)
    (hF : Represents.rep s a F) (hpf : Represents.rep s c pf) (s' : Store)
    (hrun : generated.part0.Store.check_proof_inner s a c = ok (core.result.Result.Ok Verdict.Correct, s')) :
    eo_satisfiability (argListAssumes F) false := by
  have h := check_proof_inner_spec hchk htr s hinv h64 a c F pf hF hpf
  rw [hrun] at h
  simp only [WP.dspec_ok, WP.uncurry'_pair] at h
  obtain ⟨hT, hC, hR⟩ := h trivial
  exact correct___eo_is_refutation F pf hT hC hR

/-- **The top-level theorem.** If the compiled checker says `Correct` on
handles of the assumptions `F` and the proof `pf`, then `F` is
unsatisfiable, as logos defines it (`eo_satisfiability`). The same source
states it for CpcMini (`proofs/`) and, through scripts/proofs-instance, for
the full CPC (`proofs-cpc/`).

Its boundary:
- It is about `check_proof_inner`. `Store::check_proof` is that function
  run by `with_checker_stack` on a thread with a larger stack; both are in
  `front.rs`, which is not translated.
- The theorem holds of any store with the invariant and any handles that
  stand for some `F` and `pf`. That the handles stand for what a proof
  file means is the front end's (`crates/pathos`, for the full CPC), which
  is tested, not verified; CpcMini has none.
- It is partial correctness: of a run that returns `Correct`. Other
  verdicts, errors and runs that do not return are not covered.
- `Platform64` (a 64-bit `usize`) is assumed, as in every spec. -/
theorem check_proof_correct
    (s : Store) (hinv : s.Inv) (h64 : Platform64) (a c : Term)
    (F : Eo.CArgList) (pf : Eo.CCmdList)
    (hF : Represents.rep s a F) (hpf : Represents.rep s c pf) (s' : Store)
    (hrun : generated.part0.Store.check_proof_inner s a c = ok (core.result.Result.Ok Verdict.Correct, s')) :
    eo_satisfiability (argListAssumes F) false :=
  check_proof_correct_of_spec (fun n => (specs n).eo__24eo_5fchecker_5fis_5frefutation)
    (fun n => (specs n).eo__24eo_5ftranslatable_5fproof) s hinv h64 a c F pf hF hpf s' hrun

/-- `Platform64` on a 64-bit platform: `Usize.max` is `2 ^ 64 - 1`. -/
theorem platform64_of_numBits (h : System.Platform.numBits = 64) : Platform64 := by
  unfold Platform64
  rw [Usize.max_def, Usize.numBits_def]
  simp only [UScalarTy.numBits, h]
  norm_num

/-- **The top-level theorem, on a 64-bit platform**: `check_proof_correct`
with its platform premise stated as `System.Platform.numBits = 64`. This is
the form to quote. -/
theorem check_proof_correct_64 (h : System.Platform.numBits = 64)
    (s : Store) (hinv : s.Inv) (a c : Term)
    (F : Eo.CArgList) (pf : Eo.CCmdList)
    (hF : Represents.rep s a F) (hpf : Represents.rep s c pf) (s' : Store)
    (hrun : generated.part0.Store.check_proof_inner s a c = ok (core.result.Result.Ok Verdict.Correct, s')) :
    eo_satisfiability (argListAssumes F) false :=
  check_proof_correct s hinv (platform64_of_numBits h) a c F pf hF hpf s' hrun

end pathos_compiled_checker
