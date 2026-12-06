module
public import MiniChecker.Runtime
public import CpcMini.Logos
public import PathosProofs.Util
public import PathosProofs.Store.Rep
import all Aeneas.Data.List.List

/-!
# Where lists end

`list_end` (the walk of `list_nil_of`, which `eo::cons` and
`eo::list_concat` use) keeps a side table, `list_ends`, indexed by handle.
The entry `(d, e)` of a handle, once computed, says that the handle stands
for a list of some `f` of `d` elements (`0` means no entry) that ends in the
term of `e`, where the applications of `f` end. That is the invariant here
(`EndsOK`), stated over the store's terms: the terms never change, so it
holds as long as the table is only written by `list_end`, which keeps it.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- logos's list of `f` with the elements `xs`, ending in `e`. -/
def eoList (f e : Eo.Term) : List Eo.Term → Eo.Term
  | [] => e
  | x :: xs => Eo.Term.Apply (Eo.Term.Apply f x) (eoList f e xs)

theorem eoList_append (xf e : Eo.Term) (xs ys : List Eo.Term) :
    eoList xf e (xs ++ ys) = eoList xf (eoList xf e ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eoList, ih]

/-- What the entry `e` of the handle `t` says, where it is filled: `t`
stands for a list of `d` elements of some `f`, which ends in what the
handle of `e` stands for, and that is no application of `f`. -/
def EndOK (nodes : List TermData) (t : Nat) (e : Std.U32 × Term) : Prop :=
  0 < e.1.val → ∃ (xf xl xr : Eo.Term) (ys : List Eo.Term),
    Rep nodes t xl ∧ Rep nodes e.2.val xr ∧ xl = eoList xf xr ys ∧ ys.length = e.1.val ∧
      ∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b

/-- The entry of a handle, where it is filled. -/
def endOf (ends : List (Std.U32 × Term)) (t : Nat) : Option (Std.U32 × Term) :=
  match ends[t]? with
  | some e => if 0 < e.1.val then some e else none
  | none => none

/-- Every filled entry of the table of list ends is right. -/
def EndsOK (nodes : List TermData) (ends : List (Std.U32 × Term)) : Prop :=
  ∀ (t : Nat) (e : Std.U32 × Term), ends[t]? = some e → EndOK nodes t e

theorem EndsOK.of_endOf {nodes : List TermData} {ends : List (Std.U32 × Term)}
    (h : EndsOK nodes ends) {t : Nat} {e : Std.U32 × Term} (he : endOf ends t = some e) :
    0 < e.1.val ∧ EndOK nodes t e := by
  unfold endOf at he
  cases he' : ends[t]? with
  | none => rw [he'] at he; cases he
  | some e' =>
    rw [he'] at he
    simp only at he
    by_cases hpos : 0 < e'.1.val
    · rw [ite_eq_left hpos] at he
      simp only [Option.some.injEq] at he; subst he
      exact ⟨hpos, h t _ he'⟩
    · simp [hpos] at he

theorem EndOK.mono {nodes nodes' : List TermData} (hpre : nodes <+: nodes') {t : Nat}
    {e : Std.U32 × Term} (h : EndOK nodes t e) : EndOK nodes' t e := by
  intro hpos
  obtain ⟨xf, xl, xr, ys, h1, h2, h3, h4, h5⟩ := h hpos
  exact ⟨xf, xl, xr, ys, h1.mono hpre, h2.mono hpre, h3, h4, h5⟩

theorem EndsOK.mono {nodes nodes' : List TermData} {ends : List (Std.U32 × Term)}
    (hpre : nodes <+: nodes') (h : EndsOK nodes ends) : EndsOK nodes' ends :=
  fun t e he => (h t e he).mono hpre

/-- The table of a new store, which is empty. -/
theorem EndsOK.nil (nodes : List TermData) : EndsOK nodes [] := by
  intro t e he; simp at he

theorem EndsOK.resize {nodes : List TermData} {l : List (Std.U32 × Term)} (h : EndsOK nodes l)
    (n : Nat) : EndsOK nodes (l.resize n (0#u32, 0#u32)) := by
  intro t e he hpos
  simp only [List.resize, ge_iff_le, zero_le, ite_true] at he
  by_cases ht : t < (l.take n).length
  · rw [List.getElem?_append_left ht, List.getElem?_take] at he
    split at he
    · exact h t e he hpos
    · cases he
  · rw [List.getElem?_append_right (by omega)] at he
    have := List.mem_of_getElem? he
    simp only [List.mem_replicate] at this
    rw [this.2] at hpos; simp at hpos

theorem EndsOK.set {nodes : List TermData} {l : List (Std.U32 × Term)} (h : EndsOK nodes l)
    (i : Nat) (e : Std.U32 × Term) (he : EndOK nodes i e) : EndsOK nodes (l.set i e) := by
  intro t e' he'
  rw [List.getElem?_set] at he'
  split at he'
  · rename_i hit; subst hit
    split at he'
    · cases he'; exact he
    · cases he'
  · exact h t e' he'

end pathos_compiled_checker
