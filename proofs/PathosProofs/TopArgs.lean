module
public import MiniProofs
import all CpcMini.Logos
public import CpcMini.TranslationChecks
import all CpcMini.TranslationChecks
public import PathosProofs.Tactic

/-!
# The translation checks of `check_proof_inner`

What `check_proof_inner` asks of the terms it is given, after the
refutation: that each has a translation to SMT (`has_translation`), and, for
the arguments of a step, what the rule's mask asks of each (`ArgKind`: a
term, a type, a well-formed term, a well-formed container element, a list
of terms). Stated for any calculus: what a mask asks is `KindOk`, here, and
how a rule's mask meets logos's `cmdTranslationOk` is `RuleMask`, which
`PathosProofs.Masks` proves of every rule of the calculus (CpcMini's has
no masks; the full CPC's are `proofs-cpc/PathosProofsCpc/Masks.lean`).

The generated functions are named in part 0, CpcMini's; scripts/
proofs-instance names them in the part of the full CPC's checker that
defines them.
-/

@[expose] public section

set_option linter.internalConstructors false

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-! ## What the checks mean -/

/-- A term of logos's lists (`__eo_List_cons`, ending in `__eo_List_nil`)
whose every element has a translation: the `List` kind of a mask. -/
def ListTranslates : Eo.Term → Prop
  | Eo.Term.__eo_List_nil => True
  | Eo.Term.Apply (Eo.Term.Apply Eo.Term.__eo_List_cons t) ts =>
      eoHasSmtTranslation t ∧ ListTranslates ts
  | _ => False

/-- What the kind `k` of a mask asks of an argument, as `argument_translates`
checks it. -/
def KindOk : ArgKind → Eo.Term → Prop
  | ArgKind.Term, t => eoHasSmtTranslation t
  | ArgKind.«Type», t => Smtm.__smtx_type_wf (__eo_to_smt_type t) = true
  | ArgKind.WfTerm, t =>
      eoHasSmtTranslation t ∧ Smtm.__smtx_type_wf (Smtm.__smtx_typeof (__eo_to_smt t)) = true
  | ArgKind.WfElem, t =>
      Smtm.__smtx_type_wf_component (Smtm.__smtx_typeof (__eo_to_smt t)) = true
  | ArgKind.List, t => ListTranslates t
  | ArgKind.Unknown, _ => False

/-- An argument list that meets a mask, kind by kind, as long as it. -/
def KindsOk : List ArgKind → Eo.CArgList → Prop
  | [], Eo.CArgList.nil => True
  | k :: ks, Eo.CArgList.cons a as_ => KindOk k a ∧ KindsOk ks as_
  | _, _ => False

/-- The constructor a rule is stored as (`PathosProofs.Masks` proves that
every rule is stored as a node of it, with no fields). -/
def ruleCtor (r : Eo.CRule) : schema.Constructor :=
  match Embed.enc_CRule r with
  | Tree.node c _ => c
  | _ => schema.Constructor.eo__24emb_5fStuck

/-- How the Rust's tables of masks (`mask_len`, `mask_kind`) meet logos's
`cmdTranslationOk` on a step of the rule `r`: a rule with no mask needs
every argument to translate, a rule with one needs what the mask asks. -/
def RuleMask (r : Eo.CRule) : Prop :=
  (generated.part0.Store.mask_len (ruleCtor r) = ok none ∧
      ∀ xs p, cArgListTranslationOk xs → cmdTranslationOk (Eo.CCmd.step r xs p)) ∨
  (∃ (ks : List ArgKind) (len : Std.Usize),
      generated.part0.Store.mask_len (ruleCtor r) = ok (some len) ∧ len.val = ks.length ∧
      (∀ i : Std.Usize, generated.part0.Store.mask_kind (ruleCtor r) i = ok ks[i.val]?) ∧
      ∀ xs p, KindsOk ks xs → cmdTranslationOk (Eo.CCmd.step r xs p))

/-! ## The checks of one term -/

/-- `is_native_true` of a handle of a native Boolean: the Boolean. -/
theorem Store.is_native_true_rep {s : Store} {t : Term} {b : Bool} (h : Represents.rep s t b) :
    Store.is_native_true s t = ok (core.result.Result.Ok b) := by
  unfold Store.is_native_true
  rcases Store.boolean_value_native h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    simp [hb, core.result.Result.Insts.CoreOpsTry.branch]

/-- A store that grows keeps its terms. -/
theorem prefix_of_grows {s s' : Store} (h : s.Grows s') : s.nodes.val <+: s'.nodes.val := h.nodes

/-- `$smtx_typeof` of `$eo_to_smt`: a handle of the SMT type of the
translation, from what is proved of the two programs. -/
theorem translation_type_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) (t : Term)
    (x : Eo.Term) (h : s.Rep t x) :
    generated.part0.Store.translation_type s t ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok ty => Represents.rep s' ty (Smtm.__smtx_typeof (__eo_to_smt x))
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.translation_type
  have hS := specs s.remaining
  step with hS.eo__24eo_5fto_5fsmt s t x hinv h64 le_rfl h as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨hinv1, hg1⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
    apply WP.dspec_mono (hS.eo__24smtx_5ftypeof s1 u _ hinv1 h64 (hg1.rem le_rfl) hr)
    rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
    exact ⟨hinv2, hg1.trans hg2, hr2⟩

/-- `$eo_to_smt_type`: a handle of the SMT type a term stands for. -/
theorem translation_sort_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) (t : Term)
    (x : Eo.Term) (h : s.Rep t x) :
    generated.part0.Store.translation_sort s t ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok ty => Represents.rep s' ty (__eo_to_smt_type x)
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.translation_sort
  exact (specs s.remaining).eo__24eo_5fto_5fsmt_5ftype s t x hinv h64 le_rfl h

/-- `translation_type_wf`: whether an SMT type is well-formed, as a type or
as an element of a container. -/
theorem translation_type_wf_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) (t : Term)
    (T : Smtm.SmtType) (h : Represents.rep s t T) (component : Bool) :
    generated.part0.Store.translation_type_wf s t component ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok b => b = true →
          (if component then Smtm.__smtx_type_wf_component T else Smtm.__smtx_type_wf T) = true
      | core.result.Result.Err _ => True ⦄div := by
  have hS := specs s.remaining
  unfold generated.part0.Store.translation_type_wf
  cases component with
  | true =>
    simp only [ite_true]
    step with hS.eo__24smtx_5ftype_5fwf_5fcomponent s t T hinv h64 le_rfl h
      as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv1, hg1⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
      rw [Store.is_native_true_rep hr]
      simp only [Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, fun hb => hb⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    step with hS.eo__24smtx_5ftype_5fwf s t T hinv h64 le_rfl h
      as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv1, hg1⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
      rw [Store.is_native_true_rep hr]
      simp only [Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, fun hb => hb⟩

/-- `has_translation`: `true` only of a term whose translation has an SMT
type, logos's `eoHasSmtTranslation`. -/
theorem has_translation_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) (t : Term)
    (x : Eo.Term) (h : s.Rep t x) :
    generated.part0.Store.has_translation s t ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok b => b = true → eoHasSmtTranslation x
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.has_translation
  step with translation_type_spec s hinv h64 t x h as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨hinv1, hg1⟩
  | Ok ty =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
    have hnode : ∃ c xs, Embedded.enc (Smtm.__smtx_typeof (__eo_to_smt x)) = Tree.node c xs := by
      cases Smtm.__smtx_typeof (__eo_to_smt x) <;> exact ⟨_, _, rfl⟩
    have hst : Store.is_stuck s1 ty = ok (core.result.Result.Ok false) := by
      rw [Store.is_stuck_eq, ite_eq_left hr.lt]
      obtain ⟨c, xs, hc⟩ := hnode
      have hh := hr.1
      rw [hc] at hh
      cases hh with
      | node _ _ v _ _ hd _ => simp [Store.data, hd, TermData.isStuck]
    rw [hst]
    simp only [Std.bind_ok, Bool.false_eq_true,
      ite_false]
    · obtain ⟨b, hb, hiff⟩ := Store.is_node_holds schema.Constructor.eo__24emb_5ftsm_2eNone hr.1
      rw [hb]
      simp only [Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv1, hg1, fun hnb => ?_⟩
      intro hnone
      have : b = true := by
        apply hiff.mpr
        rw [hnone]
        exact ⟨[], rfl⟩
      simp [this] at hnb

/-- The loop of the `List` kind: `true` only of a list of logos whose every
element has a translation. -/
theorem argument_translates_loop_spec (h64 : Platform64) :
    ∀ (s : Store) (list : Term) (x : Eo.Term), s.Inv → s.Rep list x →
      generated.part0.Store.argument_translates_loop s list ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok b => b = true → ListTranslates x
        | core.result.Result.Err _ => True ⦄div := by
  apply generated.part0.Store.argument_translates_loop.fixpoint_induct
    (motive := fun loop => ∀ (s : Store) (list : Term) (x : Eo.Term), s.Inv → s.Rep list x →
      loop s list ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok b => b = true → ListTranslates x
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih s list x hinv hx
    simp only
    obtain ⟨bn, hbn, hiffn⟩ := Store.is_node_holds schema.Constructor.eo__24eo_5fList_5fnil hx.1
    rw [hbn]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases hbt : bn = true
    · simp only [hbt, ite_true, WP.dspec_ok, WP.uncurry'_pair]
      obtain ⟨ys, hys⟩ := hiffn.mp hbt
      obtain ⟨rfl, -⟩ := Embed.inv_Term___eo_List_nil hys hx.2
      exact ⟨hinv, Store.Grows.refl s, fun _ => trivial⟩
    · simp only [hbt, Bool.false_eq_true, ite_false]
      rcases Store.Rep.unapply hx with ⟨fx, tl, x1, x2, rfl, hfx, htl, hu⟩ | ⟨_, hu⟩
      · rw [hu]
        simp only [Std.bind_ok, uncurry_apply_pair]
        rcases Store.Rep.unapply hfx with ⟨f, a, y1, y2, rfl, hf, ha, hu2⟩ | ⟨_, hu2⟩
        · rw [hu2]
          simp only [Std.bind_ok, uncurry_apply_pair]
          obtain ⟨bc, hbc, hiffc⟩ :=
            Store.is_node_holds schema.Constructor.eo__24eo_5fList_5fcons hf.1
          rw [hbc]
          simp only [Std.bind_ok]
          by_cases hct : bc = true
          · obtain ⟨zs, hzs⟩ := hiffc.mp hct
            obtain ⟨rfl, -⟩ := Embed.inv_Term___eo_List_cons hzs hf.2
            simp only [hct, ite_true]
            step with has_translation_spec s hinv h64 a y2 ha as ⟨r2, s1, hinv1, hg1, hr2⟩
            cases r2 with
            | Err e =>
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              exact ⟨hinv1, hg1⟩
            | Ok b2 =>
              simp only [Std.bind_ok] at hr2 ⊢
              split
              · rename_i hb2
                apply WP.dspec_mono (ih s1 tl x2 hinv1 (Represents.grows htl hg1))
                rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
                refine ⟨hinv3, hg1.trans hg3, ?_⟩
                cases r3 with
                | Ok b3 => exact fun h3 => ⟨hr2 hb2, hr3 h3⟩
                | Err _ => trivial
              · simp only [WP.dspec_ok, WP.uncurry'_pair]
                exact ⟨hinv1, hg1, fun h => by cases h⟩
          · have hcf : bc = false := by simpa using hct
            simp only [hcf, Bool.false_eq_true, ite_false, WP.dspec_ok, WP.uncurry'_pair]
            exact ⟨hinv, Store.Grows.refl s, fun h => by cases h⟩
        · rw [hu2]
          simp only [Std.bind_ok, WP.dspec_ok,
            WP.uncurry'_pair]
          exact ⟨hinv, Store.Grows.refl s, fun h => by cases h⟩
      · rw [hu]
        simp only [Std.bind_ok, WP.dspec_ok,
          WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, fun h => by cases h⟩

/-- `argument_translates`: `true` only of a term that meets what the kind
asks. -/
theorem argument_translates_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) (t : Term)
    (x : Eo.Term) (h : s.Rep t x) (k : ArgKind) :
    generated.part0.Store.argument_translates s t k ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok b => b = true → KindOk k x
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.argument_translates
  cases k with
  | Term => exact has_translation_spec s hinv h64 t x h
  | «Type» =>
    simp only
    step with translation_sort_spec s hinv h64 t x h as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv1, hg1⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
      apply WP.dspec_mono (translation_type_wf_spec s1 hinv1 h64 u _ hr false)
      rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
      exact ⟨hinv2, hg1.trans hg2, hr2⟩
  | WfTerm =>
    simp only
    step with has_translation_spec s hinv h64 t x h as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv1, hg1⟩
    | Ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
      split
      · rename_i hb
        step with translation_type_spec s1 hinv1 h64 t x (Represents.grows h hg1)
          as ⟨r1, s2, hinv2, hg2, hr1⟩
        cases r1 with
        | Err e =>
          simp [
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨hinv2, hg1.trans hg2⟩
        | Ok u =>
          simp only [Std.bind_ok] at hr1 ⊢
          apply WP.dspec_mono (translation_type_wf_spec s2 hinv2 h64 u _ hr1 false)
          rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
          refine ⟨hinv3, hg1.trans (hg2.trans hg3), ?_⟩
          cases r3 with
          | Ok b3 => exact fun hb3 => ⟨hr hb, hr3 hb3⟩
          | Err _ => trivial
      · simp only [WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv1, hg1, fun h => by cases h⟩
  | WfElem =>
    simp only
    step with translation_type_spec s hinv h64 t x h as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv1, hg1⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hr ⊢
      apply WP.dspec_mono (translation_type_wf_spec s1 hinv1 h64 u _ hr true)
      rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
      exact ⟨hinv2, hg1.trans hg2, hr2⟩
  | List => exact argument_translates_loop_spec h64 s t x hinv h
  | Unknown =>
    simp only [WP.dspec_ok, WP.uncurry'_pair]
    exact ⟨hinv, Store.Grows.refl s, trivial⟩

/-! ## Walking the input lists -/

/-- `node_fields` on a handle of a node of the constructor asked for: its
fields. -/
theorem Store.node_fields_holds {s : Store} {t : Term} {c : schema.Constructor} {xs : List Tree}
    (h : Holds s.nodes.val t.val (Tree.node c xs)) :
    ∃ v : alloc.vec.Vec Term, Store.node_fields s t (some c) = ok (core.result.Result.Ok (some v)) ∧
      HoldsList s.nodes.val v.val xs ∧ s.nodes.val[t.val]! = TermData.Node c v := by
  unfold Store.node_fields
  rw [Store.view_eq]
  have hlt := h.lt
  simp only [hlt, ite_true, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases h with
  | node _ _ v _ _ hd hl =>
    simp only [hd]
    obtain ⟨n1, h1, _⟩ := schema.Constructor.code_spec c
    simp only [h1, Std.bind_ok, ite_true, alloc.vec.CloneVec.clone_terms]
    exact ⟨v, rfl, hl, rfl⟩

/-- `node_fields` on a handle of a node of another constructor: none. -/
theorem Store.node_fields_other {s : Store} {t : Term} {c d : schema.Constructor} {xs : List Tree}
    (h : Holds s.nodes.val t.val (Tree.node d xs)) (hcd : d ≠ c) :
    Store.node_fields s t (some c) = ok (core.result.Result.Ok none) := by
  unfold Store.node_fields
  rw [Store.view_eq]
  have hlt := h.lt
  simp only [hlt, ite_true, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases h with
  | node _ _ v _ _ hd hl =>
    simp only [hd]
    obtain ⟨n1, h1, _⟩ := schema.Constructor.code_spec c
    obtain ⟨n2, h2, _⟩ := schema.Constructor.code_spec d
    simp only [h1, h2, Std.bind_ok]
    have : n2 ≠ n1 := by
      intro he; subst he; exact hcd (schema.Constructor.code_inj h2 h1)
    simp [this]


/-! ## The arguments of a step -/

/-- The loop of `arguments_translate` without a mask: `true` only where
every argument has a translation. -/
theorem arguments_translate_loop_spec (h64 : Platform64) :
    ∀ (s : Store) (args : Term) (mask : Option (schema.Constructor × Std.Usize))
      (i : Std.Usize) (xs : Eo.CArgList),
      mask = none → s.Inv → Represents.rep s args xs → i.val + args.val < 2 ^ 32 →
      generated.part0.Store.arguments_translate_loop s args mask i ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok b => b = true → cArgListTranslationOk xs
        | core.result.Result.Err _ => True ⦄div := by
  apply generated.part0.Store.arguments_translate_loop.fixpoint_induct
    (motive := fun loop => ∀ (s : Store) (args : Term)
      (mask : Option (schema.Constructor × Std.Usize)) (i : Std.Usize) (xs : Eo.CArgList),
      mask = none → s.Inv → Represents.rep s args xs → i.val + args.val < 2 ^ 32 →
      loop s args mask i ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok b => b = true → cArgListTranslationOk xs
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih s args mask i xs hmask hinv hxs hbound
    subst hmask
    simp only
    obtain ⟨bn, hbn, hiffn⟩ := Store.is_node_holds schema.Constructor.eo__24emb_5fal_2enil hxs.1
    rw [hbn]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases xs with
    | nil =>
      have : bn = true := hiffn.mpr ⟨[], rfl⟩
      simp only [this, ite_true, WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv, Store.Grows.refl s, fun _ => trivial⟩
    | cons x rest =>
      have hbf : bn = false := by
        cases bn
        · rfl
        · obtain ⟨ys, hys⟩ := hiffn.mp rfl; cases hys
      simp only [hbf, Bool.false_eq_true, ite_false]
      obtain ⟨hh, hemb⟩ := hxs
      obtain ⟨v, hv, hl, hdat⟩ := Store.node_fields_holds hh
      rw [hv]
      simp only [Std.bind_ok]
      generalize hvv : v.val = l at hl
      cases hl with
      | cons a _ _ _ ha hl =>
        cases hl with
        | cons b _ _ _ hb hl =>
          cases hl with
          | nil =>
            obtain ⟨ex, erest⟩ := hemb
            step as ⟨a', ha'⟩
            have hav : a' = a := by rw [ha']; simp [hvv]
            subst hav
            step with argument_translates_spec s hinv h64 a' x ⟨ha, ex⟩ ArgKind.Term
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
                step as ⟨b', hb'⟩
                have hbv : b' = b := by rw [hb']; simp [hvv]
                subst hbv
                have hlt : b'.val < args.val := by
                  have hwf := hinv.terms.wf args.val hh.lt
                  rw [hdat] at hwf
                  have hmem : b' ∈ v.val := by rw [hvv]; simp
                  have := hwf.1 b' hmem
                  simp only [List.length_take] at this
                  omega
                step as ⟨i1, hi1⟩
                apply WP.dspec_mono (ih s1 b' none i1 rest rfl hinv1
                  (Represents.grows ⟨hb, erest⟩ hg1) (by scalar_tac))
                rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
                refine ⟨hinv3, hg1.trans hg3, ?_⟩
                cases r3 with
                | Ok b3 => exact fun h3 => ⟨hr2 hb2, hr3 h3⟩
                | Err _ => trivial
              · simp only [WP.dspec_ok, WP.uncurry'_pair]
                exact ⟨hinv1, hg1, fun h => by cases h⟩

/-- A mask's kinds from the `n`-th on, on a list of arguments that is not
empty: its first argument meets the `n`-th kind, and the rest the rest. -/
theorem kindsOk_drop_cons {ks : List ArgKind} {n : Nat} {k : ArgKind} (hk : ks[n]? = some k)
    {x : Eo.Term} {rest : Eo.CArgList}
    (hx : KindOk k x) (hrest : KindsOk (ks.drop (n + 1)) rest) :
    KindsOk (ks.drop n) (Eo.CArgList.cons x rest) := by
  obtain ⟨hn, hkn⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.drop_eq_getElem_cons hn, hkn]
  exact ⟨hx, hrest⟩

/-- The loop of `arguments_translate` with the mask of a rule, whose kinds
are `ks`: `true` only where the arguments from the `i`-th on meet the kinds
from the `i`-th on. -/
theorem arguments_translate_loop_mask_spec (h64 : Platform64) (rc : schema.Constructor)
    (len : Std.Usize) (ks : List ArgKind) (hlen : len.val = ks.length)
    (hk : ∀ i : Std.Usize, generated.part0.Store.mask_kind rc i = ok ks[i.val]?) :
    ∀ (s : Store) (args : Term) (mask : Option (schema.Constructor × Std.Usize))
      (i : Std.Usize) (xs : Eo.CArgList),
      mask = some (rc, len) → s.Inv → Represents.rep s args xs → i.val + args.val < 2 ^ 32 →
      generated.part0.Store.arguments_translate_loop s args mask i ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok b => b = true → KindsOk (ks.drop i.val) xs
        | core.result.Result.Err _ => True ⦄div := by
  apply generated.part0.Store.arguments_translate_loop.fixpoint_induct
    (motive := fun loop => ∀ (s : Store) (args : Term)
      (mask : Option (schema.Constructor × Std.Usize)) (i : Std.Usize) (xs : Eo.CArgList),
      mask = some (rc, len) → s.Inv → Represents.rep s args xs → i.val + args.val < 2 ^ 32 →
      loop s args mask i ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok b => b = true → KindsOk (ks.drop i.val) xs
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih s args mask i xs hmask hinv hxs hbound
    subst hmask
    simp only
    obtain ⟨bn, hbn, hiffn⟩ := Store.is_node_holds schema.Constructor.eo__24emb_5fal_2enil hxs.1
    rw [hbn]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases xs with
    | nil =>
      have : bn = true := hiffn.mpr ⟨[], rfl⟩
      simp only [this, ite_true, uncurry_apply_pair, WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, fun hi => ?_⟩
      have hil : i = len := by simpa using hi
      subst hil
      rw [List.drop_eq_nil_of_le (by omega)]
      trivial
    | cons x rest =>
      have hbf : bn = false := by
        cases bn
        · rfl
        · obtain ⟨ys, hys⟩ := hiffn.mp rfl; cases hys
      simp only [hbf, Bool.false_eq_true, ite_false]
      obtain ⟨hh, hemb⟩ := hxs
      obtain ⟨v, hv, hl, hdat⟩ := Store.node_fields_holds hh
      rw [hv]
      simp only [Std.bind_ok, uncurry_apply_pair, hk i]
      cases hki : ks[i.val]? with
      | none =>
        simp only [WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, fun h => by cases h⟩
      | some k =>
        simp only
        generalize hvv : v.val = l at hl
        cases hl with
        | cons a _ _ _ ha hl =>
          cases hl with
          | cons b _ _ _ hb hl =>
            cases hl with
            | nil =>
              obtain ⟨ex, erest⟩ := hemb
              step as ⟨a', ha'⟩
              have hav : a' = a := by rw [ha']; simp [hvv]
              subst hav
              step with argument_translates_spec s hinv h64 a' x ⟨ha, ex⟩ k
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
                  step as ⟨b', hb'⟩
                  have hbv : b' = b := by rw [hb']; simp [hvv]
                  subst hbv
                  have hlt : b'.val < args.val := by
                    have hwf := hinv.terms.wf args.val hh.lt
                    rw [hdat] at hwf
                    have hmem : b' ∈ v.val := by rw [hvv]; simp
                    have := hwf.1 b' hmem
                    simp only [List.length_take] at this
                    omega
                  step as ⟨i1, hi1⟩
                  apply WP.dspec_mono (ih s1 b' (some (rc, len)) i1 rest rfl hinv1
                    (Represents.grows ⟨hb, erest⟩ hg1) (by scalar_tac))
                  rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
                  refine ⟨hinv3, hg1.trans hg3, ?_⟩
                  cases r3 with
                  | Ok b3 =>
                    intro h3
                    have h3' := hr3 h3
                    rw [show i1.val = i.val + 1 by scalar_tac] at h3'
                    exact kindsOk_drop_cons hki (hr2 hb2) h3'
                  | Err _ => trivial
                · simp only [WP.dspec_ok, WP.uncurry'_pair]
                  exact ⟨hinv1, hg1, fun h => by cases h⟩

/-- `arguments_translate` of the assumptions (no rule): `true` only where
every one has a translation. -/
theorem arguments_translate_spec (h64 : Platform64) (s : Store) (hinv : s.Inv) (args : Term)
    (xs : Eo.CArgList) (h : Represents.rep s args xs) :
    generated.part0.Store.arguments_translate s args none ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok b => b = true → cArgListTranslationOk xs
      | core.result.Result.Err _ => True ⦄div := by
  have hb : 0 + args.val < 2 ^ 32 := by
    have : args.val < 2 ^ 32 := by scalar_tac
    simpa using this
  unfold generated.part0.Store.arguments_translate
  simp only [Std.bind_ok]
  exact arguments_translate_loop_spec h64 s args none 0#usize xs rfl hinv h hb

/-- `arguments_translate` of the arguments of a step of the rule `r`, given
how its mask meets logos's side condition (`RuleMask`, which
`PathosProofs.Masks` proves of every rule): `true` only where the step meets
`cmdTranslationOk`. -/
theorem arguments_translate_rule_spec (h64 : Platform64) (s : Store) (hinv : s.Inv) (args : Term)
    (r : Eo.CRule) (hr : RuleMask r) (xs : Eo.CArgList) (h : Represents.rep s args xs) :
    generated.part0.Store.arguments_translate s args (some (ruleCtor r)) ⦃ res s' =>
      s'.Inv ∧ s.Grows s' ∧
      match res with
      | core.result.Result.Ok b => b = true → ∀ p, cmdTranslationOk (Eo.CCmd.step r xs p)
      | core.result.Result.Err _ => True ⦄div := by
  have hb : (0#usize : Std.Usize).val + args.val < 2 ^ 32 := by
    have : args.val < 2 ^ 32 := by scalar_tac
    simpa using this
  unfold generated.part0.Store.arguments_translate
  rcases hr with ⟨hnone, hok⟩ | ⟨ks, len, hlen, hlk, hkind, hok⟩
  · simp only [hnone, Std.bind_ok]
    apply WP.dspec_mono (arguments_translate_loop_spec h64 s args none 0#usize xs rfl hinv h hb)
    rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
    refine ⟨hinv2, hg2, ?_⟩
    cases r2 with
    | Ok b => exact fun hb2 p => hok xs p (hr2 hb2)
    | Err _ => trivial
  · simp only [hlen, Std.bind_ok]
    apply WP.dspec_mono (arguments_translate_loop_mask_spec h64 (ruleCtor r) len ks hlk hkind
      s args _ 0#usize xs rfl hinv h hb)
    rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
    refine ⟨hinv2, hg2, ?_⟩
    cases r2 with
    | Ok b =>
      intro hb2 p
      have h2 := hr2 hb2
      exact hok xs p (by simpa using h2)
    | Err _ => trivial

end pathos_compiled_checker
