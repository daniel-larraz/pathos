module
public import CpcChecker
public import Cpc.Logos
import all Cpc.Logos
public import Cpc.SmtEval
import all Cpc.SmtEval
public import PathosProofs.Runtime.Lists
public import PathosProofs.Runtime.Ops

/-!
# Lists of an operator that nests to the left (CPC only)

CPC's `-`, `/`, `/_total`, `div`, `div_total`, `re.diff` and `xor` nest to
the left (`Constructor::is_left_assoc`), and none has a nil: logos's
`__eo_is_list_nil` is false for them, whatever the term. So their lists
have no nil, and `eo::list_meq` of one is stuck in logos, in Ethos and in
the runtime, whose `list_parts` asks `$eo_is_list_nil` about where the walk
ends. Every other operator does not nest to the left (`not_left_or_left_op`),
so the list builtins' specs that take `NotLeftNested` cover, with the ones
here, an operator that is not a constant (`$aci_norm_eq`'s `f`).
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- The seven operators of CPC that nest to the left. -/
def LeftOp (xf : Eo.Term) : Prop :=
  xf = Eo.Term.UOp Eo.UserOp.neg ∨ xf = Eo.Term.UOp Eo.UserOp.qdiv ∨
  xf = Eo.Term.UOp Eo.UserOp.qdiv_total ∨ xf = Eo.Term.UOp Eo.UserOp.div ∨
  xf = Eo.Term.UOp Eo.UserOp.div_total ∨ xf = Eo.Term.UOp Eo.UserOp.re_diff ∨
  xf = Eo.Term.UOp Eo.UserOp.xor

/-- Any operator does not nest to the left, or is one of the seven that do. -/
theorem not_left_or_left_op (xf : Eo.Term) : NotLeftNested xf ∨ LeftOp xf := by
  by_cases hL : LeftOp xf
  · exact Or.inr hL
  left
  intro c ts h
  rw [Embed.embedded_enc_Term] at h
  cases xf
  case UOp op =>
    simp only [Embed.enc_Term, Tree.node.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases op <;> first | (exfalso; apply hL; simp [LeftOp]; done) | rfl
  case UOp1 op _ =>
    simp only [Embed.enc_Term, Tree.node.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases op <;> rfl
  case UOp2 op _ _ =>
    simp only [Embed.enc_Term, Tree.node.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases op <;> rfl
  case UOp3 op _ _ _ =>
    simp only [Embed.enc_Term, Tree.node.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases op <;> rfl
  all_goals simp only [Embed.enc_Term, Tree.node.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, -⟩ := h
    rfl

theorem LeftOp.ne_stuck {xf : Eo.Term} (hL : LeftOp xf) : xf ≠ Eo.Term.Stuck := by
  rcases hL with h | h | h | h | h | h | h <;> subst h <;> nofun

/-- None of the seven has a nil. -/
theorem is_list_nil_left {xf : Eo.Term} (hL : LeftOp xf) (x : Eo.Term) :
    Eo.__eo_is_list_nil xf x ≠ Eo.Term.Boolean true := by
  rcases hL with h | h | h | h | h | h | h <;> subst h <;>
    (unfold Eo.__eo_is_list_nil; split <;> simp_all)

theorem requires_of_stuck (a b : Eo.Term) : Eo.__eo_requires a b Eo.Term.Stuck = Eo.Term.Stuck := by
  simp only [Eo.__eo_requires, SmtEval.native_ite]
  split <;> (try split) <;> rfl

/-- The nil of a list that ends in a term that is not a nil of `xf` is stuck. -/
theorem get_nil_rec_not_nil {xf xr : Eo.Term} (hnf : xf ≠ Eo.Term.Stuck)
    (hend : ∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b)
    (hn : Eo.__eo_is_list_nil xf xr ≠ Eo.Term.Boolean true) :
    Eo.__eo_get_nil_rec xf xr = Eo.Term.Stuck := by
  unfold Eo.__eo_get_nil_rec
  split
  · rfl
  · rfl
  · rename_i g x y _
    by_cases hg : xf = g
    · subst hg; exact absurd rfl (hend x y)
    · simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, hg]
  · simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, hn]

/-- So the nil of any list of one is stuck. -/
theorem get_nil_rec_left {xf : Eo.Term} (hL : LeftOp xf) (y : Eo.Term) :
    Eo.__eo_get_nil_rec xf y = Eo.Term.Stuck := by
  by_cases he : ∃ x b, y = Eo.Term.Apply (Eo.Term.Apply xf x) b
  · obtain ⟨x, b, rfl⟩ := he
    have ih := get_nil_rec_left hL b
    rcases hL with h | h | h | h | h | h | h <;> subst h <;>
      (show Eo.__eo_requires _ _ (Eo.__eo_get_nil_rec _ b) = _
       rw [ih]; exact requires_of_stuck _ _)
  · exact get_nil_rec_not_nil hL.ne_stuck (fun a b h => he ⟨a, b, h⟩) (is_list_nil_left hL _)
termination_by sizeOf y
decreasing_by all_goals (simp_wf; subst_vars; simp only [Eo.Term.Apply.sizeOf_spec]; omega)

/-- `eo::list_meq` of one is stuck. -/
theorem list_meq_left {xf : Eo.Term} (hL : LeftOp xf) (y z : Eo.Term) :
    Eo.__eo_list_meq xf y z = Eo.Term.Stuck := by
  show Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z)) _ _ = _
  rw [get_nil_rec_left hL, get_nil_rec_left hL]
  rfl

theorem is_left_assoc_ok (c : schema.Constructor) : ∃ b, c.is_left_assoc = ok b := by
  cases c <;> exact ⟨_, rfl⟩

/-- `is_left_assoc` on a handle answers. -/
theorem is_left_assoc_some (s : Store) {fh : Term} {xf : Eo.Term} (hf : s.Rep fh xf) :
    ∃ b, generated.part0.Store.is_left_assoc s fh = ok (core.result.Result.Ok b) := by
  unfold generated.part0.Store.is_left_assoc
  rw [Store.view_eq]
  simp only [hf.lt, ite_true, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  case h_6 c _ _ =>
    obtain ⟨b, hb⟩ := is_left_assoc_ok c
    exact ⟨b, by rw [hb]; simp only [Std.bind_ok]⟩
  all_goals exact ⟨_, rfl⟩

/-- A step down a list, either way: handles of the store, and the rest
smaller than the list. -/
theorem list_step_any_spec (s : Store) (hinv : s.Inv) {fh lh : Term} {xl : Eo.Term}
    (hl : s.Rep lh xl) (left : Bool) (count : Std.Usize) :
    generated.part0.Store.list_step s fh left lh count ⦃ r =>
      match r with
      | core.result.Result.Ok (some (e, r')) =>
        (∃ xe, s.Rep e xe) ∧ (∃ xr, s.Rep r' xr) ∧ r'.val < lh.val
      | _ => True ⦄ := by
  unfold generated.part0.Store.list_step
  rcases Store.Rep.unapply hl with ⟨g, b, xg, xb, rfl, hg, hb, hu⟩ | ⟨hne, hu⟩
  · simp only [hu, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rcases Store.Rep.unapply hg with ⟨hd, a, xh, xa, rfl, hh, ha, hu2⟩ | ⟨hne2, hu2⟩
    · have hblt := Store.unapply_lt hinv hu
      have halt := Store.unapply_lt hinv hu2
      simp [hu2, term_ne]
      by_cases hfh : fh = hd
      · simp only [hfh, lift, Std.bind_ok]
        split_ifs <;> simp [WP.spec_ok] <;>
          first | exact ⟨⟨_, hb⟩, ⟨_, ha⟩, by omega⟩ | exact ⟨⟨_, ha⟩, ⟨_, hb⟩, by omega⟩
      · have hv : ¬ ((fh.val : Nat) = (hd.val : Nat)) := fun h => hfh (UScalar.eq_of_val_eq h)
        simp [hv]
    · simp [hu2, WP.spec_ok]
  · simp [hu, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

/-- The walk down a list, either way, ends at a handle of the store. -/
theorem list_elements_loop_any_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) (fh : Term)
    (left : Bool) :
    ∀ (out : alloc.vec.Vec Term) (lh : Term) (more : Bool) (xl : Eo.Term),
      s.Rep lh xl → out.val.length + lh.val < s.nodes.length + 1 →
      generated.part0.Store.list_elements_loop s fh left out lh more ⦃ r =>
        match r with
        | core.result.Result.Ok (_, rest) => ∃ xr, s.Rep rest xr
        | core.result.Result.Err _ => True ⦄div := by
  apply generated.part0.Store.list_elements_loop.fixpoint_induct s fh left
    (motive := fun loop => ∀ (out : alloc.vec.Vec Term) (lh : Term) (more : Bool)
      (xl : Eo.Term), s.Rep lh xl → out.val.length + lh.val < s.nodes.length + 1 →
      loop out lh more ⦃ r =>
        match r with
        | core.result.Result.Ok (_, rest) => ∃ xr, s.Rep rest xr
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih out lh more xl hl hsz
    simp only
    split
    · step with list_step_any_spec s hinv hl left (alloc.vec.Vec.len out) as ⟨r, hr⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok o =>
        cases o with
        | none =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          exact ih out lh false xl hl hsz
        | some p =>
          obtain ⟨e, r'⟩ := p
          obtain ⟨⟨xe, he⟩, ⟨xr, hr'⟩, hlt⟩ := hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          show (do let out1 ← out.push e; loop out1 r' more) ⦃ r => _ ⦄div
          have hmax := hinv.table.hmax
          have hcap : out.val.length < Usize.max := by
            have : (2 : Nat) ^ 40 ≤ Usize.max := h64
            simp only [alloc.vec.Vec.length] at hmax hsz
            have : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
            omega
          step with alloc.vec.Vec.push_spec out e hcap as ⟨out1, hout1⟩
          have hsz1 : out1.val.length + r'.val < s.nodes.length + 1 := by
            rw [hout1]; simp only [List.length_append, List.length_singleton]; omega
          exact ih out1 r' more xr hr' hsz1
    · simp only [WP.dspec_ok]
      exact ⟨xl, hl⟩

/-- `list_parts` of one of the seven: never a list. -/
theorem list_parts_left_spec (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh lh : Term} {xf xl : Eo.Term}
    (hf : s.Rep fh xf) (hl : s.Rep lh xl) (hL : LeftOp xf) :
    generated.part0.Store.list_parts s fh lh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some _) => False
      | _ => True ⦄div := by
  unfold generated.part0.Store.list_parts
  obtain ⟨left, hleft⟩ := is_left_assoc_some s hf
  rw [hleft]
  simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  unfold generated.part0.Store.list_elements
  have hsz : (alloc.vec.Vec.new Term).val.length + lh.val < s.nodes.length + 1 := by
    have := hl.lt; simp only [alloc.vec.Vec.new, alloc.vec.Vec.length] at this ⊢; simp; omega
  step with list_elements_loop_any_spec s hinv h64 fh left (alloc.vec.Vec.new Term) lh true xl
    hl hsz as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok p =>
    obtain ⟨out, rest⟩ := p
    obtain ⟨xr, hrest⟩ := hr
    simp only
    step with hnil s fh rest xf xr hinv h64 hrem hf hrest as ⟨r2, s1, hinv1, hg1, hr2⟩
    cases r2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok v =>
      simp only at hr2
      rcases Store.boolean_value_term hr2 with ⟨hv, hb⟩ | ⟨hv, hb⟩ | ⟨hv, hb⟩
      · exact absurd hv (is_list_nil_left hL xr)
      · simp only [hb, Std.bind_ok, Bool.false_eq_true, ite_false, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv1, hg1, trivial⟩
      · simp only [hb, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv1, hg1, trivial⟩

/-- `list_pair` of one of the seven: never a pair of lists. -/
theorem list_pair_left_spec (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh xh yh : Term} {xf xa : Eo.Term}
    (hf : s.Rep fh xf) (hx : s.Rep xh xa) (hL : LeftOp xf) :
    generated.part0.Store.list_pair s fh xh yh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some _) => False
      | _ => True ⦄div := by
  unfold generated.part0.Store.list_pair
  step with list_parts_left_spec n hnil s hinv h64 hrem hf hx hL as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv1, hg1⟩
  | Ok o =>
    cases o with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      exact ⟨hinv1, hg1, trivial⟩
    | some p => exact hr.elim

end pathos_compiled_checker
