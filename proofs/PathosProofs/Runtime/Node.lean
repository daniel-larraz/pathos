module
public import MiniChecker.Runtime
public import PathosProofs.Util
public import PathosProofs.Store.Tree
public import PathosProofs.Store.Sem

/-!
# `construct` and `destruct` of a data constructor, over trees

Every constructor that the runtime stores as a node over its fields
(`Embedding::Data`: all but the stuck term, applications, object literals,
user operators and variables; and `Embedding::Var`, variables, which the
runtime stores the same way) is built and taken apart the same way. Here once, for
all of them, in terms of `Holds`: what `construct` gives on handles of
some trees is a handle of the node over them, and `destruct` on a handle
of a tree finds the handles of its fields exactly when the tree is a node
of that constructor. Neither changes what an earlier handle unfolds to;
`destruct` does not change the store.

Written by hand.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- A handle whose data is the stuck term unfolds to the stuck tree. -/
theorem HoldsList.stuck_mem {nodes : List TermData} {hs : List Term} {xs : List Tree}
    (h : HoldsList nodes hs xs) {a : Term} (ha : a ∈ hs)
    (hd : nodes[a.val]! = TermData.Stuck) : Tree.stuck ∈ xs := by
  induction hs generalizing xs with
  | nil => cases ha
  | cons x hs' ih =>
    cases h with
    | cons _ _ y ys hy hl =>
      rcases List.mem_cons.mp ha with rfl | ha
      · have : y = Tree.stuck := Holds.functional hy (Holds.stuck _ hy.lt hd)
        rw [this]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hl ha)

/-- A stuck tree among those of handles is that of a handle whose data is
the stuck term. -/
theorem HoldsList.mem_stuck {nodes : List TermData} {hs : List Term} {xs : List Tree}
    (h : HoldsList nodes hs xs) (hm : Tree.stuck ∈ xs) :
    ∃ a ∈ hs, nodes[a.val]! = TermData.Stuck := by
  induction hs generalizing xs with
  | nil => cases h; cases hm
  | cons x hs' ih =>
    cases h with
    | cons _ _ y ys hy hl =>
      rcases List.mem_cons.mp hm with he | hm
      · subst he
        cases hy with | stuck _ _ hd => exact ⟨x, List.mem_cons_self .., hd⟩
      · obtain ⟨a, ha, hd⟩ := ih hl hm
        exact ⟨a, List.mem_cons_of_mem _ ha, hd⟩

/-- `construct` of a data constructor on handles of the trees `xs` gives a
handle of the node over them, where a strict constructor (a user operator
or a variable) has no stuck field. -/
theorem Store.construct_holds (s : Store) (c : schema.Constructor) (args : Slice Term)
    (xs : List Tree) (hinv : s.Inv) (h64 : Platform64) (hemb : c.embedding = ok Embedding.Data ∨ c.embedding = ok Embedding.Var)
    (hargs : HoldsList s.nodes.val args.val xs) (hns : c.Strict → Tree.stuck ∉ xs) :
    Store.construct s c args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Holds s'.nodes.val t.val (Tree.node c xs)
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_data_spec s c args hinv h64 hemb)
  rintro ⟨r, s'⟩ ⟨hinv', hext, hres⟩
  simp only [WP.uncurry'_pair] at hres ⊢
  refine ⟨hinv', hext.grows, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    simp only at hres ⊢
    obtain ⟨hlt, hres⟩ := hres
    rcases hres with ⟨hc, ⟨a, ha, hd⟩, -, -⟩ | ⟨-, v, hv, hd⟩
    · exact absurd (HoldsList.stuck_mem hargs ha hd) (hns hc)
    · exact Holds.node t.val c v xs hlt hd (by rw [hv]; exact HoldsList.mono hext.grows.nodes hargs)

/-- `construct` of a strict constructor (a user operator or a variable) on
handles of trees one of which is the stuck tree gives the stuck term, as
`apply` does for an application. -/
theorem Store.construct_holds_stuck (s : Store) (c : schema.Constructor) (args : Slice Term)
    (xs : List Tree) (hinv : s.Inv) (h64 : Platform64) (hemb : c.embedding = ok Embedding.Data ∨ c.embedding = ok Embedding.Var)
    (hargs : HoldsList s.nodes.val args.val xs) (hc : c.Strict) (hst : Tree.stuck ∈ xs) :
    Store.construct s c args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Holds s'.nodes.val t.val Tree.stuck
      | core.result.Result.Err _ => True ⦄div := by
  apply WP.dspec_mono (Store.construct_data_spec s c args hinv h64 hemb)
  rintro ⟨r, s'⟩ ⟨hinv', hext, hres⟩
  simp only [WP.uncurry'_pair] at hres ⊢
  refine ⟨hinv', hext.grows, ?_⟩
  cases r with
  | Err e => trivial
  | Ok t =>
    simp only at hres ⊢
    obtain ⟨hlt, hres⟩ := hres
    rcases hres with ⟨-, -, rfl, rfl⟩ | ⟨hns, -⟩
    · exact Holds.stuck 0 hinv.terms.nonempty hinv.terms.stuck0
    · obtain ⟨a, ha, hd⟩ := HoldsList.mem_stuck hargs hst
      exact absurd hd (hns hc a ha)

/-- `destruct` of a data constructor on a handle of the tree `x`: the
handles of the fields of `x` if it is a node of that constructor, nothing
otherwise; the store is the same. -/
theorem Store.destruct_holds {s : Store} {t : Term} {x : Tree} (c : schema.Constructor)
    (hemb : c.embedding = ok Embedding.Data ∨ c.embedding = ok Embedding.Var) (h : Holds s.nodes.val t.val x) :
    (∃ (v : alloc.vec.Vec Term) (xs : List Tree), x = Tree.node c xs ∧
      HoldsList s.nodes.val v.val xs ∧
      Store.destruct s c t = ok (core.result.Result.Ok (some v), s)) ∨
    ((∀ xs, x ≠ Tree.node c xs) ∧
      Store.destruct s c t = ok (core.result.Result.Ok none, s)) := by
  rw [Store.destruct_data_eq s c t hemb]
  have hlt := h.lt
  simp only [hlt, ite_true]
  unfold Store.data
  cases h with
  | node _ d v xs _ hd hl =>
    rw [hd]
    by_cases hdc : d = c
    · subst hdc
      left; exact ⟨v, xs, rfl, hl, by simp⟩
    · right
      refine ⟨fun ys he => ?_, by simp [hdc]⟩
      injection he with h1 _
      exact hdc h1
  | stuck _ _ hd => right; exact ⟨(fun _ he => by cases he), by simp [hd]⟩
  | lit _ _ _ hd => right; exact ⟨(fun _ he => by cases he), by simp [hd]⟩
  | native _ _ _ hd => right; exact ⟨(fun _ he => by cases he), by simp [hd]⟩
  | userop _ _ _ hd => right; exact ⟨(fun _ he => by cases he), by simp [hd]⟩
  | apply _ _ _ _ _ _ hd _ _ => right; exact ⟨(fun _ he => by cases he), by simp [hd]⟩

/-- `is_node` with a constructor, on a handle of a tree: whether the tree
is a node of that constructor. -/
theorem Store.is_node_holds {s : Store} {t : Term} {x : Tree} (c : schema.Constructor)
    (h : Holds s.nodes.val t.val x) :
    ∃ b, Store.is_node s t (some c) = ok (core.result.Result.Ok b) ∧
      (b = true ↔ ∃ xs, x = Tree.node c xs) := by
  unfold Store.is_node
  rw [Store.view_eq]
  have hlt := h.lt
  simp only [hlt, ite_true, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases h with
  | node _ d v xs _ hd hl =>
    simp only [hd]
    obtain ⟨n1, h1, _⟩ := schema.Constructor.code_spec c
    obtain ⟨n2, h2, _⟩ := schema.Constructor.code_spec d
    simp only [h1, h2, Std.bind_ok]
    by_cases hdc : d = c
    · subst hdc
      have : n2 = n1 := by rw [h1] at h2; simpa using h2.symm
      exact ⟨_, rfl, by simp [this]⟩
    · have : n2 ≠ n1 := by
        intro heq; subst heq; exact hdc (schema.Constructor.code_inj h2 h1)
      exact ⟨_, rfl, by simp [this, hdc]⟩
  | stuck _ _ hd => exact ⟨false, by simp [hd], by simp⟩
  | lit _ _ _ hd => exact ⟨false, by simp [hd], by simp⟩
  | native _ _ _ hd => exact ⟨false, by simp [hd], by simp⟩
  | userop _ _ _ hd => exact ⟨false, by simp [hd], by simp⟩
  | apply _ _ _ _ _ _ hd _ _ => exact ⟨false, by simp [hd], by simp⟩

/-- `construct` of the stuck term (`$emb_Stuck`, without fields) gives the
handle of the stuck term, 0, and leaves the store as it was. -/
theorem Store.construct_stuck_spec (s : Store) (args : Slice Term)
    (hargs : args.val = []) (hinv : s.Inv) (_h64 : Platform64) :
    Store.construct s schema.Constructor.eo__24emb_5fStuck args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t Eo.Term.Stuck
      | core.result.Result.Err _ => True ⦄div := by
  unfold Store.construct
  obtain ⟨n, hn⟩ := schema.Constructor.arity_ok schema.Constructor.eo__24emb_5fStuck
  rw [hn]
  simp only [Std.bind_ok]
  by_cases harity : (n != args.len) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true harity)]
    simp only [WP.dspec_ok, WP.uncurry'_pair]
    exact ⟨hinv, Store.Grows.refl s, trivial⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false harity)]
    step with Store.check_handles_loop_spec as ⟨r, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv, Store.Grows.refl s⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      have hemb : schema.Constructor.embedding schema.Constructor.eo__24emb_5fStuck =
          ok Embedding.Stuck := rfl
      rw [hemb]
      have hlen : args.length = 0 := by simp [Slice.length, hargs]
      simp only [Std.bind_ok, core.slice.Slice.is_empty, hlen, decide_true, ite_true,
        Store.stuck_eq, WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv, Store.Grows.refl s, Store.Inv.rep_stuck hinv⟩


/-- `is_constant` says true only of a handle of the store whose data is the
node of `c` without fields. -/
theorem Store.is_constant_true (s : Store) (t : Term) (c : schema.Constructor) :
    Store.is_constant s t c ⦃ b => b = true → t.val < s.nodes.length ∧
      ∃ v : alloc.vec.Vec Term, v.val = [] ∧ s.nodes.val[t.val]! = TermData.Node c v ⦄ := by
  unfold Store.is_constant
  simp only [lift, core.slice.Slice.get, Std.bind_ok]
  split
  · simp
  · rename_i td heq
    have hd : (s.nodes.deref).val = s.nodes.val := by simp [alloc.vec.Vec.deref]
    simp [hd] at heq
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp heq
    split
    case h_6 d fields =>
      obtain ⟨n1, h1, _⟩ := schema.Constructor.code_spec d
      obtain ⟨n2, h2, _⟩ := schema.Constructor.code_spec c
      simp only [h1, h2, Std.bind_ok]
      by_cases hdc : n1 = n2
      · simp only [hdc, ite_true, alloc.vec.Vec.is_empty, WP.spec_ok]
        intro he
        refine ⟨hlt, fields, ?_, ?_⟩
        · simpa [alloc.vec.Vec.length] using he
        · rw [getElem!_eq _ _ hlt, hget, schema.Constructor.code_inj h1 (hdc ▸ h2)]
      · simp [hdc]
    all_goals simp

/-- `constant` of a data constructor: a handle of the node of `c` without
fields, the one it remembers if that is one (the store is then the same),
else what `construct` gives, which it then remembers. -/
theorem Store.constant_holds (s : Store) (c : schema.Constructor) (hinv : s.Inv) (h64 : Platform64)
    (hemb : c.embedding = ok Embedding.Data ∨ c.embedding = ok Embedding.Var) :
    Store.constant s c ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Holds s'.nodes.val t.val (Tree.node c [])
      | core.result.Result.Err _ => True ⦄div := by
  -- what `construct` on no fields gives, and the same store with other
  -- remembered handles
  have hcons : ∀ args : Slice Term, args.val = [] →
      Store.construct s c args ⦃ r s' =>
        s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok t => Holds s'.nodes.val t.val (Tree.node c [])
        | core.result.Result.Err _ => True ⦄div := fun args hargs =>
    Store.construct_holds s c args [] hinv h64 hemb (by rw [hargs]; exact HoldsList.nil)
      (fun _ h => by cases h)
  have hwith : ∀ (s' : Store) (v : alloc.vec.Vec Std.U32), s'.Inv → s.Grows s' →
      ({ s' with constants := v } : Store).Inv ∧ s.Grows { s' with constants := v } :=
    fun s' v hi hg =>
      ⟨⟨⟨hi.table.hslots, hi.table.hbound, hi.table.hlen, hi.table.hmax, hi.table.hcache,
          hi.table.placed, hi.table.hhash, hi.table.nodup⟩,
        ⟨hi.terms.nonempty, hi.terms.stuck0, hi.terms.wf⟩,
        ⟨hi.cache.wf, hi.cache.entries, hi.cache.types, hi.cache.count⟩, hi.jumps, hi.ends⟩,
       ⟨hg.nodes, hg.limits, hg.depth, hg.budget⟩⟩
  unfold Store.constant
  obtain ⟨n, hn, _⟩ := schema.Constructor.code_spec c
  simp only [hn, Std.bind_ok]
  step as ⟨i1, hi1⟩
  split
  · step as ⟨i3, hi3⟩
    step with Store.is_constant_true as ⟨b, hb⟩
    split
    · rename_i hbt
      obtain ⟨hlt, v, hv, hd⟩ := hb hbt
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, Holds.node i3.val c v [] hlt hd ?_⟩
      rw [hv]; exact HoldsList.nil
    · step as ⟨sl, hsl⟩
      step with hcons sl (by rw [hsl]; rfl) as ⟨r, s1, hinv1, hg1, hr⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨hinv1, hg1⟩
      | Ok t =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        split
        · step as ⟨x, back, hback⟩
          simp only [WP.dspec_ok, WP.uncurry'_pair]
          exact ⟨(hwith s1 _ hinv1 hg1).1, (hwith s1 _ hinv1 hg1).2, hr⟩
        · simp only [WP.dspec_ok, WP.uncurry'_pair]
          exact ⟨hinv1, hg1, hr⟩
  · step as ⟨sl, hsl⟩
    step with hcons sl (by rw [hsl]; rfl) as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨hinv1, hg1⟩
    | Ok t =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      split
      · step as ⟨x, back, hback⟩
        simp only [WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨(hwith s1 _ hinv1 hg1).1, (hwith s1 _ hinv1 hg1).2, hr⟩
      · simp only [WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv1, hg1, hr⟩

/-! ## The tests in front of a case (rust-meta's `try_` functions) -/

/-- The tree `x` is the node of `c` without fields under `d` applications,
as their function: `(c y1 … yd)` of a constant `c`. -/
def Tree.HeadIs : Tree → Nat → schema.Constructor → Prop
  | x, 0, c => x = Tree.node c []
  | Tree.apply f _, d + 1, c => Tree.HeadIs f d c
  | _, _ + 1, _ => False

theorem Store.head_is_loop_spec (s : Store) (depth : Std.U32) (c : schema.Constructor)
    (t : Term) (d : Std.U32) (hd : d.val ≤ depth.val) :
    Store.head_is_loop s depth c t d ⦃ b => b = false →
      ∀ x, Holds s.nodes.val t.val x → ¬ x.HeadIs (depth.val - d.val) c ⦄div := by
  revert t d
  apply Store.head_is_loop.fixpoint_induct s depth c
    (motive := fun f => ∀ (t : Term) (d : Std.U32), d.val ≤ depth.val →
      f t d ⦃ b => b = false →
        ∀ x, Holds s.nodes.val t.val x → ¬ x.HeadIs (depth.val - d.val) c ⦄div)
  · prove_adm
  · intro loop ih t d hd
    have hdr : (s.nodes.deref).val = s.nodes.val := by simp [alloc.vec.Vec.deref]
    simp only [lift, core.slice.Slice.get, Std.bind_ok]
    split
    · rename_i hlt
      have hk : depth.val - d.val = (depth.val - d.val - 1) + 1 := by scalar_tac
      split
      · simp
      · rename_i td heq
        simp [hdr] at heq
        obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp heq
        have hdat : s.nodes.val[t.val]! = td := by rw [getElem!_eq _ _ hl, hget]
        split
        case h_5 f a =>
          step as ⟨d1, hd1⟩
          have hd1' : d1.val = d.val + 1 := by scalar_tac
          have hlt' : d.val < depth.val := by scalar_tac
          apply WP.dspec_mono (ih f d1 (by omega))
          intro b hb hbf x hx hh
          rw [hk] at hh
          cases hx with
          | apply _ f' a' x1 y1 _ hd' hf' _ =>
            rw [hdat] at hd'
            cases hd'
            have : depth.val - d1.val = depth.val - d.val - 1 := by omega
            exact hb hbf x1 hf' (by rw [this]; exact hh)
          | stuck _ _ hd' => rw [hdat] at hd'; cases hd'
          | lit _ _ _ hd' => rw [hdat] at hd'; cases hd'
          | native _ _ _ hd' => rw [hdat] at hd'; cases hd'
          | userop _ _ _ hd' => rw [hdat] at hd'; cases hd'
          | node _ _ _ _ _ hd' _ => rw [hdat] at hd'; cases hd'
        all_goals
          simp only [WP.dspec_ok]
          intro _ x hx hh
          rw [hk] at hh
          cases hx <;> simp_all [Tree.HeadIs]
    · rename_i hge
      have hk : depth.val - d.val = 0 := by scalar_tac
      split
      · simp
      · rename_i td heq
        simp [hdr] at heq
        obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp heq
        have hdat : s.nodes.val[t.val]! = td := by rw [getElem!_eq _ _ hl, hget]
        split
        case h_6 e fields =>
          obtain ⟨n1, h1, _⟩ := schema.Constructor.code_spec e
          obtain ⟨n2, h2, _⟩ := schema.Constructor.code_spec c
          simp only [h1, h2, Std.bind_ok]
          by_cases hec : n1 = n2
          · simp only [hec, ite_true, alloc.vec.Vec.is_empty, WP.dspec_ok]
            intro hb x hx hh
            rw [hk] at hh
            simp only [Tree.HeadIs] at hh
            subst hh
            cases hx with
            | node _ _ v xs _ hd' hxs =>
              rw [hdat] at hd'
              cases hd'
              have hl0 := hxs.length
              simp only [List.length_nil] at hl0
              simp [alloc.vec.Vec.length, hl0] at hb
            | _ => simp_all
          · simp only [hec, ite_false, WP.dspec_ok]
            intro _ x hx hh
            rw [hk] at hh
            simp only [Tree.HeadIs] at hh
            subst hh
            cases hx with
            | node _ _ v xs _ hd' hxs =>
              rw [hdat] at hd'
              cases hd'
              exact hec (by rw [h1] at h2; simpa using h2)
            | _ => simp_all
        all_goals
          simp only [WP.dspec_ok]
          intro _ x hx hh
          rw [hk] at hh
          simp only [Tree.HeadIs] at hh
          subst hh
          cases hx <;> simp_all

/-- `head_is` answers `false` only of a handle whose tree is not the
constant `c` under `depth` applications. -/
theorem Store.head_is_spec (s : Store) (t : Term) (depth : Std.U32) (c : schema.Constructor) :
    Store.head_is s t depth c ⦃ b => b = false →
      ∀ x, Holds s.nodes.val t.val x → ¬ x.HeadIs depth.val c ⦄div := by
  unfold Store.head_is
  apply WP.dspec_mono (Store.head_is_loop_spec s depth c t 0#u32 (by simp))
  intro b hb hbf x hx
  simpa using hb hbf x hx

/-- A case behind `may_destruct` of the constructor and term its first
`destruct` is of: the test fails only where that `destruct` answers
`none`, and the case with it. -/
theorem Store.guard_destruct {α : Type} (s : Store) (c : schema.Constructor) (t : Term)
    (K : (core.result.Result (Option (alloc.vec.Vec Term)) CheckError × Store) →
      Result (core.result.Result (Option α) CheckError × Store))
    (hK : K (core.result.Result.Ok none, s) = ok (core.result.Result.Ok none, s)) :
    (do
      let b ← Store.may_destruct s c t
      if b then Store.destruct s c t >>= K
      else ok (core.result.Result.Ok none, s)) = (Store.destruct s c t >>= K) := by
  conv => rhs; unfold Store.destruct
  cases h : Store.may_destruct s c t with
  | ret b => cases b <;> simp [Store.destruct, h, hK]
  | vis i k =>
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := funext (fun x => x.elim)
      subst hk
      have hf : (Result.vis (.fail e) PEmpty.elim : Result Bool) = Result.fail e := rfl
      rw [hf]
      simp
  | div => simp

end pathos_compiled_checker
