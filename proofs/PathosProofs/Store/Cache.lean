module
public import MiniChecker.Runtime
public import PathosProofs.Util
public import PathosProofs.Store.Table
import all Aeneas.Std.Core.Core

/-!
# The cache of program results, as a table

`ProgramCache` keeps the results of programs by program and arguments, in
a second open-addressed table. What is proved of it is what the checker's
correctness needs, and no more:

* its operations do not panic on a table that is well formed, and keep it
  well formed;
* what `get` answers is the result of an entry with that program and
  those arguments, which the entry keeps as `keys[start..start + len]`
  (`entryKey`);
* `insert` adds one entry, for its program, arguments and result, or
  leaves the entries as they were.

That `get` finds every entry is not proved, and not needed: a cache that
misses is slower, not wrong.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

instance : Inhabited cache.ProgramEntry :=
  ⟨{ program := 0#u32, start := 0#u32, len := 0#u32, result := 0#u32 }⟩

/-- The arguments an entry is for, its key: `keys[start..start + len]`, of
the cache's `keys`. -/
def entryKey (keys : List Term) (e : cache.ProgramEntry) : List Term :=
  keys.slice e.start.val (e.start.val + e.len.val)

/-- An entry's key stays when keys are pushed after it. -/
theorem entryKey_append {keys : List Term} {e : cache.ProgramEntry}
    (h : e.start.val + e.len.val ≤ keys.length) (more : List Term) :
    entryKey (keys ++ more) e = entryKey keys e := by
  unfold entryKey List.slice
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

/-- The key of an entry whose key was pushed last. -/
theorem entryKey_last (keys args : List Term) (e : cache.ProgramEntry)
    (hs : e.start.val = keys.length) (hl : e.len.val = args.length) :
    entryKey (keys ++ args) e = args := by
  unfold entryKey List.slice
  rw [hs, hl, List.drop_left]
  simp

/-- The table of a program cache is well formed: a slot names an entry,
and an entry's key is within `keys`. -/
structure CacheWf (pc : cache.ProgramCache) : Prop where
  valid : ∀ p : Nat, (pc.slots.val[p]!).2 ≠ 0#u32 →
    (pc.slots.val[p]!).2.val ≤ pc.entries.length
  hmax : pc.entries.length ≤ U32.max
  keys : ∀ e ∈ pc.entries.val, e.start.val + e.len.val ≤ pc.keys.length

theorem cache.ProgramCache.hash_loop_spec (args : Slice Term) (h : Std.U64) (i : Std.Usize) :
    cache.ProgramCache.hash_loop args h i ⦃ _ => True ⦄div := by
  revert h i
  apply cache.ProgramCache.hash_loop.fixpoint_induct args
    (motive := fun f => ∀ (h : Std.U64) (i : Std.Usize), f h i ⦃ _ => True ⦄div)
  · prove_adm
  · intro loop ih h i
    simp only
    split
    · step*
    · simp

@[step]
theorem cache.ProgramCache.hash_spec (program : cache.ProgramId) (args : Slice Term) :
    cache.ProgramCache.hash program args ⦃ _ => True ⦄div := by
  unfold cache.ProgramCache.hash
  step
  step
  step with cache.ProgramCache.hash_loop_spec
  step*

theorem cache.ProgramCache.matches_loop_spec (args key : Slice Term)
    (hlen : key.length = args.length) (i : Std.Usize) :
    cache.ProgramCache.matches_loop args key i ⦃ b =>
      b = true → ∀ j : Nat, i.val ≤ j → j < args.length → key.val[j]! = args.val[j]! ⦄div := by
  revert i
  apply cache.ProgramCache.matches_loop.fixpoint_induct args key
    (motive := fun f => ∀ i : Std.Usize, f i ⦃ b =>
      b = true → ∀ j : Nat, i.val ≤ j → j < args.length → key.val[j]! = args.val[j]! ⦄div)
  · prove_adm
  · intro loop ih i
    simp only
    split
    · rename_i hlt
      have hilt : i.val < args.val.length := by scalar_tac
      have hilt' : i.val < key.val.length := by
        have : key.val.length = args.val.length := hlen
        omega
      step as ⟨t, ht⟩
      step as ⟨t1, ht1⟩
      split
      · simp
      · rename_i heq
        step as ⟨i2, hi2⟩
        apply WP.dspec_mono (ih i2)
        intro b hb hbt j hj hjl
        by_cases hji : j = i.val
        · subst hji
          rw [getElem!_eq _ _ hilt, getElem!_eq _ _ hilt', ← ht, ← ht1]
          simp at heq; scalar_tac
        · exact hb hbt j (by omega) hjl
    · rename_i hge
      simp only [WP.dspec_ok]
      intro _ j hj hjl
      exfalso; scalar_tac

/-- `matches` answers `true` only for an entry of that program with those
arguments. -/
@[step]
theorem cache.ProgramCache.matches_spec (pc : cache.ProgramCache) (e : cache.ProgramEntry)
    (he : e.start.val + e.len.val ≤ pc.keys.length) (program : cache.ProgramId)
    (args : Slice Term) :
    cache.ProgramCache.matches pc e program args ⦃ b =>
      b = true → e.program = program ∧ entryKey pc.keys.val e = args.val ⦄div := by
  unfold cache.ProgramCache.matches
  dsimp only
  split
  · simp
  · rename_i hp
    step as ⟨i1, hi1⟩
    split
    · simp
    · rename_i hl
      have hlv : e.len.val = args.length := by simp at hl; scalar_tac
      have hkmax : pc.keys.length ≤ Usize.max := by scalar_tac
      step as ⟨start, hstart⟩
      step as ⟨i4, hi4⟩
      step as ⟨key, hkey, hklen⟩
      have hlen : key.length = args.length := by scalar_tac
      apply WP.dspec_mono (cache.ProgramCache.matches_loop_spec args key hlen 0#usize)
      intro b hb hbt
      refine ⟨by simp at hp; scalar_tac, ?_⟩
      have hk : key.val = entryKey pc.keys.val e := by
        rw [hkey]; unfold entryKey
        rw [show start.val = e.start.val by scalar_tac,
          show i4.val = e.start.val + e.len.val by scalar_tac]
      rw [← hk]
      apply List.ext_getElem! hlen
      intro j
      by_cases hj : j < args.length
      · exact hb hbt j (by simp) hj
      · have h1 : ¬ j < args.val.length := hj
        have h2 : ¬ j < key.val.length := by
          have : key.val.length = args.val.length := hlen
          omega
        simp [h1, h2]

/-- What `find` answers: a slot, and if it is taken, by an entry of that
program with those arguments. -/
def CacheHit (pc : cache.ProgramCache) (program : cache.ProgramId) (args : Slice Term)
    (slot : Nat) : Prop :=
  slot < pc.slots.length ∧
  ((pc.slots.val[slot]!).2 ≠ 0#u32 →
    (pc.entries.val[(pc.slots.val[slot]!).2.val - 1]!).program = program ∧
    entryKey pc.keys.val (pc.entries.val[(pc.slots.val[slot]!).2.val - 1]!) = args.val)

theorem cache.ProgramCache.find_loop_spec (pc : cache.ProgramCache) (hwf : CacheWf pc)
    (program : cache.ProgramId) (args : Slice Term) (mask : Std.Usize)
    (hmask : mask.val < pc.slots.length) (h : Std.U32) (slot : Std.Usize)
    (hslot : slot.val < pc.slots.length) :
    cache.ProgramCache.find_loop pc.entries pc.keys pc.slots pc.max_entries program args mask h
      slot ⦃ r => CacheHit pc program args r.val ⦄div := by
  revert slot
  apply cache.ProgramCache.find_loop.fixpoint_induct pc.entries pc.keys pc.slots pc.max_entries
    program args mask h
    (motive := fun f => ∀ slot : Std.Usize, slot.val < pc.slots.length →
      f slot ⦃ r => CacheHit pc program args r.val ⦄div)
  · prove_adm
  · intro loop ih slot hslot
    simp only
    step as ⟨sh, index, hp⟩
    have hidx : pc.slots.val[slot.val]! = (sh, index) := by
      first | (rw [hp]; exact getElem!_eq _ _ hslot) | (rw [← hp]; exact getElem!_eq _ _ hslot) | simp_all
    split
    · rename_i hz
      simp only [WP.dspec_ok]
      refine ⟨hslot, fun hne => absurd ?_ hne⟩
      rw [hidx]; exact hz
    · rename_i hnz
      have hv := hwf.valid slot.val (by rw [hidx]; exact hnz)
      rw [hidx] at hv
      simp only at hv
      have hpos : 0 < index.val := by scalar_tac
      split
      · step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        have hi1v : i1.val = index.val - 1 := by rw [hi1]; scalar_tac
        have hi1lt : i1.val < pc.entries.val.length := by
          have : pc.entries.val.length = pc.entries.length := rfl
          omega
        step as ⟨pe, hpe⟩
        have hmem : pe ∈ pc.entries.val := by rw [hpe]; exact List.getElem_mem hi1lt
        step with cache.ProgramCache.matches_spec pc pe (hwf.keys pe hmem) program args as ⟨b, hb⟩
        split
        · rename_i hbt
          simp only [WP.dspec_ok]
          refine ⟨hslot, fun _ => ?_⟩
          rw [hidx]
          simp only
          rw [← hi1v, getElem!_eq _ _ hi1lt, ← hpe]
          exact hb hbt
        · step as ⟨i2, hi2⟩
          step as ⟨slot1, hs1⟩
          apply ih slot1
          have : slot1.val ≤ mask.val := by rw [hs1]; simp; exact Nat.and_le_right
          omega
      · step as ⟨i2, hi2⟩
        step as ⟨slot1, hs1⟩
        apply ih slot1
        have : slot1.val ≤ mask.val := by rw [hs1]; simp; exact Nat.and_le_right
        omega

/-- `find` on a table with slots. -/
theorem cache.ProgramCache.find_spec (pc : cache.ProgramCache) (hwf : CacheWf pc)
    (hne : 0 < pc.slots.length) (program : cache.ProgramId) (args : Slice Term)
    (hash : Std.U64) :
    cache.ProgramCache.find pc program args hash ⦃ r => CacheHit pc program args r.val ⦄div := by
  unfold cache.ProgramCache.find
  step as ⟨mask, hmask⟩
  step as ⟨h⟩
  step as ⟨i1⟩
  step as ⟨slot, hslot⟩
  have hm : mask.val < pc.slots.length := by scalar_tac
  apply cache.ProgramCache.find_loop_spec pc hwf program args mask hm h slot
  have : slot.val ≤ mask.val := by rw [hslot]; simp; exact Nat.and_le_right
  omega

/-- What `get` answers is the result of an entry with that program and
those arguments. -/
theorem cache.ProgramCache.get_spec (pc : cache.ProgramCache) (hwf : CacheWf pc)
    (program : cache.ProgramId) (args : Slice Term) :
    cache.ProgramCache.get pc program args ⦃ r =>
      ∀ v, r = some v → ∃ e, e ∈ pc.entries.val ∧ e.program = program ∧
        entryKey pc.keys.val e = args.val ∧ e.result = v ⦄div := by
  unfold cache.ProgramCache.get
  step as ⟨b, hb⟩
  split
  · simp
  · rename_i hne
    have hpos : 0 < pc.slots.length := by
      simp [hb] at hne; exact List.length_pos_of_ne_nil hne
    step with cache.ProgramCache.hash_spec as ⟨hash⟩
    step with cache.ProgramCache.find_spec pc hwf hpos as ⟨slot, hhit'⟩
    obtain ⟨hlt, hhit⟩ := hhit'
    step as ⟨sh, index, hp⟩
    have hidx : pc.slots.val[slot.val]! = (sh, index) := by
      first | (rw [hp]; exact getElem!_eq _ _ hlt) | (rw [← hp]; exact getElem!_eq _ _ hlt) | simp_all
    split
    · simp
    · rename_i hnz
      have hv := hwf.valid slot.val (by rw [hidx]; exact hnz)
      rw [hidx] at hv
      simp only at hv
      have hpos' : 0 < index.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = index.val - 1 := by rw [hi1]; scalar_tac
      have hi1lt : i1.val < pc.entries.val.length := by
        have : pc.entries.val.length = pc.entries.length := rfl
        omega
      step as ⟨pe, hpe⟩
      simp only [WP.dspec_ok]
      intro v hv'
      have hh := hhit (by rw [hidx]; exact hnz)
      rw [hidx] at hh
      simp only at hh
      rw [← hi1v, getElem!_eq _ _ hi1lt, ← hpe] at hh
      refine ⟨pe, ?_, hh.1, hh.2, by simpa using hv'⟩
      rw [hpe]; exact List.getElem_mem hi1lt

/-- Every slot names an entry among the first `n`. -/
def SlotsValid (slots : List (Std.U32 × Std.U32)) (n : Nat) : Prop :=
  ∀ p : Nat, (slots[p]!).2 ≠ 0#u32 → (slots[p]!).2.val ≤ n

theorem SlotsValid.set {slots : List (Std.U32 × Std.U32)} {n : Nat} (h : SlotsValid slots n)
    (z : Nat) {x : Std.U32 × Std.U32} (hx : x.2.val ≤ n) : SlotsValid (slots.set z x) n := by
  intro p hp
  by_cases hpz : z = p
  · subst hpz
    by_cases hz : z < slots.length
    · simp [hz]; exact hx
    · have : (slots.set z x)[z]! = slots[z]! := by simp [hz]
      rw [this] at hp ⊢; exact h z hp
  · have : (slots.set z x)[p]! = slots[p]! := by simp [List.getElem?_set_ne hpz]
    rw [this] at hp ⊢; exact h p hp

theorem SlotsValid.mono {slots : List (Std.U32 × Std.U32)} {n m : Nat} (h : SlotsValid slots n)
    (hnm : n ≤ m) : SlotsValid slots m :=
  fun p hp => Nat.le_trans (h p hp) hnm

theorem SlotsValid.replicate (k n : Nat) :
    SlotsValid (List.replicate k ((0#u32, 0#u32) : Std.U32 × Std.U32)) n := by
  intro p hp
  exfalso; apply hp
  by_cases h : p < k <;> simp [h]
  rfl

theorem cache.ProgramCache.grow_loop0_loop0_spec (m : Std.Usize)
    (slots : alloc.vec.Vec (Std.U32 × Std.U32)) (hm : m.val < slots.length) (slot : Std.Usize)
    (hslot : slot.val < slots.length) :
    cache.ProgramCache.grow_loop0_loop0 m slots slot ⦃ r => r.val < slots.length ⦄div := by
  revert slot
  apply cache.ProgramCache.grow_loop0_loop0.fixpoint_induct m slots
    (motive := fun f => ∀ slot : Std.Usize, slot.val < slots.length →
      f slot ⦃ r => r.val < slots.length ⦄div)
  · prove_adm
  · intro loop ih slot hslot
    simp only
    step as ⟨a, i1, hp⟩
    split
    · step as ⟨i2, hi2⟩
      step as ⟨slot1, hs1⟩
      apply ih slot1
      have : slot1.val ≤ m.val := by rw [hs1]; simp; exact Nat.and_le_right
      scalar_tac
    · simp only [WP.dspec_ok]; exact hslot

theorem cache.ProgramCache.grow_loop1_loop0_spec (size : Std.Usize)
    (slots : alloc.vec.Vec (Std.U32 × Std.U32)) (hsize : size.val = slots.length)
    (slot : Std.Usize) (hslot : slot.val < slots.length) :
    cache.ProgramCache.grow_loop1_loop0 size slots slot ⦃ r => r.val < slots.length ⦄div := by
  revert slot
  apply cache.ProgramCache.grow_loop1_loop0.fixpoint_induct size slots
    (motive := fun f => ∀ slot : Std.Usize, slot.val < slots.length →
      f slot ⦃ r => r.val < slots.length ⦄div)
  · prove_adm
  · intro loop ih slot hslot
    simp only
    step as ⟨a, i, hp⟩
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨slot1, hs1⟩
      apply ih slot1
      have : slot1.val ≤ i2.val := by rw [hs1]; simp; exact Nat.and_le_right
      scalar_tac
    · simp only [WP.dspec_ok]; exact hslot

theorem cache.ProgramCache.grow_loop0_spec (v : alloc.vec.Vec cache.ProgramEntry)
    (v1 : alloc.vec.Vec Term) (v2 : alloc.vec.Vec (Std.U32 × Std.U32))
    (hold : SlotsValid v2.val v.length)
    (hkeys : ∀ e ∈ v.val, e.start.val + e.len.val ≤ v1.length)
    (slots : alloc.vec.Vec (Std.U32 × Std.U32)) (i : Std.Usize)
    (hlen : slots.length = 16) (hvalid : SlotsValid slots.val v.length) :
    cache.ProgramCache.grow_loop0 v v1 v2 slots i ⦃ slots' =>
      slots'.length = slots.length ∧ SlotsValid slots'.val v.length ⦄div := by
  revert slots i
  apply cache.ProgramCache.grow_loop0.fixpoint_induct v v1 v2
    (motive := fun f => ∀ (slots : alloc.vec.Vec (Std.U32 × Std.U32)) (i : Std.Usize),
      slots.length = 16 → SlotsValid slots.val v.length →
      f slots i ⦃ slots' =>
        slots'.length = slots.length ∧ SlotsValid slots'.val v.length ⦄div)
  · prove_adm
  · intro loop ih slots i hlen hvalid
    simp only
    split
    · rename_i hlt
      step as ⟨h, index, hp⟩
      have hidx : v2.val[i.val]! = (h, index) := by
        first | (rw [hp]; exact getElem!_eq _ _ (by scalar_tac)) | (rw [← hp]; exact getElem!_eq _ _ (by scalar_tac)) | simp_all
      split
      · rename_i hnz
        have hv := hold i.val (by rw [hidx]; simpa using hnz)
        rw [hidx] at hv
        simp only at hv
        have hpos : 0 < index.val := by
          have : index ≠ 0#u32 := by simpa using hnz
          scalar_tac
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        have hi3lt : i3.val < v.val.length := by
          have : v.val.length = v.length := rfl
          scalar_tac
        step as ⟨entry, hentry⟩
        have hmem : entry ∈ v.val := by rw [hentry]; exact List.getElem_mem hi3lt
        have hk := hkeys entry hmem
        have hkmax : v1.length ≤ Usize.max := by scalar_tac
        step as ⟨start, hstart⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨s, hs⟩
        step as ⟨hash⟩
        step as ⟨i6⟩
        step as ⟨i7, hi7⟩
        step as ⟨slot, hslot⟩
        have hslotlt : slot.val < slots.length := by
          have : slot.val ≤ i7.val := by rw [hslot]; simp; exact Nat.and_le_right
          scalar_tac
        step with cache.ProgramCache.grow_loop0_loop0_spec i7 slots (by scalar_tac) slot hslotlt
          as ⟨slot1, hslot1⟩
        step as ⟨old, back, hold', hback⟩
        step as ⟨i8, hi8⟩
        have hset : (back (h, index)).val = slots.val.set slot1.val (h, index) := by simp [hback]
        have hlen' : (back (h, index)).length = slots.length := by
          simp [alloc.vec.Vec.length, hset]
        apply WP.dspec_mono (ih (back (h, index)) i8 (by rw [hlen']; exact hlen)
          (by rw [hset]; exact hvalid.set _ hv))
        intro slots' ⟨h1, h2⟩
        exact ⟨by rw [h1, hlen'], h2⟩
      · step as ⟨i2, hi2⟩
        exact ih slots i2 hlen hvalid
    · simp only [WP.dspec_ok]
      exact ⟨trivial, hvalid⟩

theorem cache.ProgramCache.grow_loop1_spec (v : alloc.vec.Vec cache.ProgramEntry)
    (v1 : alloc.vec.Vec Term) (v2 : alloc.vec.Vec (Std.U32 × Std.U32)) (size : Std.Usize)
    (hold : SlotsValid v2.val v.length)
    (hkeys : ∀ e ∈ v.val, e.start.val + e.len.val ≤ v1.length)
    (slots : alloc.vec.Vec (Std.U32 × Std.U32)) (i : Std.Usize)
    (hlen : slots.length = size.val ∧ 0 < size.val) (hvalid : SlotsValid slots.val v.length) :
    cache.ProgramCache.grow_loop1 v v1 v2 size slots i ⦃ slots' =>
      slots'.length = slots.length ∧ SlotsValid slots'.val v.length ⦄div := by
  revert slots i
  apply cache.ProgramCache.grow_loop1.fixpoint_induct v v1 v2 size
    (motive := fun f => ∀ (slots : alloc.vec.Vec (Std.U32 × Std.U32)) (i : Std.Usize),
      slots.length = size.val ∧ 0 < size.val → SlotsValid slots.val v.length →
      f slots i ⦃ slots' =>
        slots'.length = slots.length ∧ SlotsValid slots'.val v.length ⦄div)
  · prove_adm
  · intro loop ih slots i hlen hvalid
    simp only
    split
    · rename_i hlt
      step as ⟨h, index, hp⟩
      have hidx : v2.val[i.val]! = (h, index) := by
        first | (rw [hp]; exact getElem!_eq _ _ (by scalar_tac)) | (rw [← hp]; exact getElem!_eq _ _ (by scalar_tac)) | simp_all
      split
      · rename_i hnz
        have hv := hold i.val (by rw [hidx]; simpa using hnz)
        rw [hidx] at hv
        simp only at hv
        have hpos : 0 < index.val := by
          have : index ≠ 0#u32 := by simpa using hnz
          scalar_tac
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        have hi3lt : i3.val < v.val.length := by
          have : v.val.length = v.length := rfl
          scalar_tac
        step as ⟨entry, hentry⟩
        have hmem : entry ∈ v.val := by rw [hentry]; exact List.getElem_mem hi3lt
        have hk := hkeys entry hmem
        have hkmax : v1.length ≤ Usize.max := by scalar_tac
        step as ⟨start, hstart⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨s, hs⟩
        step as ⟨hash⟩
        step as ⟨i6⟩
        step as ⟨i7, hi7⟩
        step as ⟨slot, hslot⟩
        have hslotlt : slot.val < slots.length := by
          have : slot.val ≤ i7.val := by rw [hslot]; simp; exact Nat.and_le_right
          scalar_tac
        step with cache.ProgramCache.grow_loop1_loop0_spec size slots (by scalar_tac) slot hslotlt
          as ⟨slot1, hslot1⟩
        step as ⟨old, back, hold', hback⟩
        step as ⟨i8, hi8⟩
        have hset : (back (h, index)).val = slots.val.set slot1.val (h, index) := by simp [hback]
        have hlen' : (back (h, index)).length = slots.length := by
          simp [alloc.vec.Vec.length, hset]
        apply WP.dspec_mono (ih (back (h, index)) i8 (by rw [hlen']; exact hlen)
          (by rw [hset]; exact hvalid.set _ hv))
        intro slots' ⟨h1, h2⟩
        exact ⟨by rw [h1, hlen'], h2⟩
      · step as ⟨i2, hi2⟩
        exact ih slots i2 hlen hvalid
    · simp only [WP.dspec_ok]
      exact ⟨trivial, hvalid⟩

theorem cache.ProgramCache.insert_loop0_spec (keys : List Term) (args : Slice Term)
    (hcap : keys.length + args.length ≤ U32.max) (v : alloc.vec.Vec Term) (i : Std.Usize)
    (hi : i.val ≤ args.length) (hv : v.val = keys ++ args.val.take i.val) :
    cache.ProgramCache.insert_loop0 v args i ⦃ v' => v'.val = keys ++ args.val ⦄div := by
  revert v i
  apply cache.ProgramCache.insert_loop0.fixpoint_induct args
    (motive := fun f => ∀ (v : alloc.vec.Vec Term) (i : Std.Usize),
      i.val ≤ args.length → v.val = keys ++ args.val.take i.val →
      f v i ⦃ v' => v'.val = keys ++ args.val ⦄div)
  · prove_adm
  · intro loop ih v i hi hv
    simp only
    split
    · rename_i hlt
      have hilt : i.val < args.val.length := by scalar_tac
      step as ⟨t, ht⟩
      have hvlen : v.val.length = keys.length + i.val := by
        rw [hv]; simp; omega
      step as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      apply ih v1 i2 (by scalar_tac)
      rw [hv1, hv, hi2, ht, List.take_succ_eq_append_getElem hilt, List.append_assoc]
    · rename_i hge
      simp only [WP.dspec_ok]
      rw [hv, List.take_of_length_le]
      have : args.val.length = args.length := rfl
      scalar_tac

theorem cache.ProgramCache.insert_loop1_spec (keys : List Term) (args : Slice Term)
    (hcap : keys.length + args.length ≤ U32.max) (v : alloc.vec.Vec Term) (i : Std.Usize)
    (hi : i.val ≤ args.length) (hv : v.val = keys ++ args.val.take i.val) :
    cache.ProgramCache.insert_loop1 v args i ⦃ v' => v'.val = keys ++ args.val ⦄div := by
  revert v i
  apply cache.ProgramCache.insert_loop1.fixpoint_induct args
    (motive := fun f => ∀ (v : alloc.vec.Vec Term) (i : Std.Usize),
      i.val ≤ args.length → v.val = keys ++ args.val.take i.val →
      f v i ⦃ v' => v'.val = keys ++ args.val ⦄div)
  · prove_adm
  · intro loop ih v i hi hv
    simp only
    split
    · rename_i hlt
      have hilt : i.val < args.val.length := by scalar_tac
      step as ⟨t, ht⟩
      have hvlen : v.val.length = keys.length + i.val := by
        rw [hv]; simp; omega
      step as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      apply ih v1 i2 (by scalar_tac)
      rw [hv1, hv, hi2, ht, List.take_succ_eq_append_getElem hilt, List.append_assoc]
    · rename_i hge
      simp only [WP.dspec_ok]
      rw [hv, List.take_of_length_le]
      have : args.val.length = args.length := rfl
      scalar_tac

/-- `grow` keeps the entries, their keys and the table well formed; when
it answers `true` the table has slots. -/
theorem cache.ProgramCache.grow_spec (pc : cache.ProgramCache) (hwf : CacheWf pc) :
    cache.ProgramCache.grow pc ⦃ b pc' =>
      CacheWf pc' ∧ pc'.entries = pc.entries ∧ pc'.keys = pc.keys ∧
      pc'.max_entries = pc.max_entries ∧
      (b = true → 0 < pc'.slots.length) ∧ (b = false → pc' = pc) ⦄div := by
  unfold cache.ProgramCache.grow
  step as ⟨b, hb⟩
  split
  · step with alloc.vec.from_elem_spec (BuiltinClone (Std.U32 × Std.U32)) (0#u32, 0#u32) _ rfl as ⟨slots, hslots, hslen⟩
    step with cache.ProgramCache.grow_loop0_spec pc.entries pc.keys pc.slots hwf.valid hwf.keys
      slots 0#usize (by simpa using hslen) (by rw [hslots]; exact SlotsValid.replicate _ _)
      as ⟨slots1, hl1, hv1⟩
    simp only [WP.dspec_ok, WP.uncurry'_pair]
    refine ⟨⟨hv1, hwf.hmax, hwf.keys⟩, trivial, trivial, trivial, ?_, by simp⟩
    intro _
    show 0 < slots1.length
    rw [hl1]; simp [hslen]
  · rename_i hne
    have hpos : 0 < pc.slots.length := by
      simp [hb] at hne; exact List.length_pos_of_ne_nil hne
    step as ⟨o, ho⟩
    cases o with
    | none => simp; exact hwf
    | some size =>
      simp only at ho ⊢
      obtain ⟨_, hsize, _⟩ := ho
      step with alloc.vec.from_elem_spec (BuiltinClone (Std.U32 × Std.U32)) (0#u32, 0#u32) _ rfl as ⟨slots, hslots, hslen⟩
      have hsz : 0 < size.val := by
        have : pc.slots.len.val = pc.slots.length := by scalar_tac
        rw [hsize, this]; omega
      step with cache.ProgramCache.grow_loop1_spec pc.entries pc.keys pc.slots size hwf.valid
        hwf.keys slots 0#usize ⟨by simpa using hslen, hsz⟩
        (by rw [hslots]; exact SlotsValid.replicate _ _)
        as ⟨slots1, hl1, hv1⟩
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨⟨hv1, hwf.hmax, hwf.keys⟩, trivial, trivial, trivial, ?_, by simp⟩
      intro _
      show 0 < slots1.length
      rw [hl1, hslen]; exact hsz

/-- What `insert` may do to a cache: every entry it has after is one it
had, with the same key, or the entry for the program, arguments and result
given. -/
def CacheAdds (pc pc' : cache.ProgramCache) (program : cache.ProgramId) (args : Slice Term)
    (result : Term) : Prop :=
  CacheWf pc' ∧ pc'.max_entries = pc.max_entries ∧
  ∀ e ∈ pc'.entries.val,
    (e ∈ pc.entries.val ∧ entryKey pc'.keys.val e = entryKey pc.keys.val e) ∨
    (e.program = program ∧ entryKey pc'.keys.val e = args.val ∧ e.result = result)

theorem CacheAdds.refl (pc : cache.ProgramCache) (hwf : CacheWf pc) (program : cache.ProgramId)
    (args : Slice Term) (result : Term) : CacheAdds pc pc program args result :=
  ⟨hwf, rfl, fun _ he => Or.inl ⟨he, rfl⟩⟩

/-- The end of `insert`, in either of its two branches. -/
theorem cache.ProgramCache.insert_tail (pc : cache.ProgramCache) (hwf : CacheWf pc)
    (program : cache.ProgramId) (args : Slice Term) (result : Term)
    (hpos : 0 < pc.slots.length) (hlt : pc.entries.length < U32.max)
    (hcap : pc.keys.length + args.length ≤ U32.max)
    (loopf : alloc.vec.Vec Term → Slice Term → Std.Usize → Result (alloc.vec.Vec Term))
    (hloop : loopf pc.keys args 0#usize ⦃ v => v.val = pc.keys.val ++ args.val ⦄div) :
    (do
      let hash ← cache.ProgramCache.hash program args
      let slot ← cache.ProgramCache.find pc program args hash
      let (_, i12) ← pc.slots.index_usize slot
      if (i12 != 0#u32) = true
      then ok pc
      else do
        let start ← lift (UScalar.cast .U32 pc.keys.len)
        let v ← loopf pc.keys args 0#usize
        let i15 ← lift (UScalar.cast .U32 args.len)
        let v1 ← pc.entries.push ({ program, start, len := i15, result } : cache.ProgramEntry)
        let i16 ← lift (UScalar.cast .U32 hash)
        let i18 ← lift (UScalar.cast .U32 v1.len)
        let (_, index_mut_back) ← pc.slots.index_mut_usize slot
        ok { pc with entries := v1, keys := v, slots := index_mut_back (i16, i18) }) ⦃ pc' =>
      CacheAdds pc pc' program args result ⦄div := by
  step with cache.ProgramCache.hash_spec as ⟨hash⟩
  step with cache.ProgramCache.find_spec pc hwf hpos as ⟨slot, hhit⟩
  obtain ⟨hslot, _⟩ := hhit
  step as ⟨_, i12, hp⟩
  split
  · simp only [WP.dspec_ok]
    exact CacheAdds.refl pc hwf program args result
  · step as ⟨start, hstart⟩
    step with hloop as ⟨v, hv⟩
    step as ⟨i15, hi15⟩
    step as ⟨v1, hv1⟩
    step as ⟨i16⟩
    step as ⟨i18, hi18⟩
    step as ⟨old, back, hold, hback⟩
    simp only [WP.dspec_ok]
    have hv1len : v1.length = pc.entries.length + 1 := by simp [alloc.vec.Vec.length, hv1]
    have hi18v : i18.val = pc.entries.length + 1 := by rw [hi18]; scalar_tac
    have hvlen : v.length = pc.keys.length + args.length := by
      simp [alloc.vec.Vec.length, hv]
    have hs : start.val = pc.keys.val.length := by rw [hstart]; scalar_tac
    have hl : i15.val = args.val.length := by rw [hi15]; scalar_tac
    refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩
    · show SlotsValid (back (i16, i18)).val v1.length
      have hset : (back (i16, i18)).val = pc.slots.val.set slot.val (i16, i18) := by
        simp [hback]
      rw [hset, hv1len]
      exact (SlotsValid.mono hwf.valid (Nat.le_succ _)).set _ (by show i18.val ≤ _; omega)
    · show v1.length ≤ U32.max
      rw [hv1len]; omega
    · show ∀ e ∈ v1.val, e.start.val + e.len.val ≤ v.length
      intro e he
      rw [hv1] at he
      rcases List.mem_append.mp he with h1 | h2
      · have := hwf.keys e h1
        omega
      · simp only [List.mem_singleton] at h2
        subst h2
        simp only
        have : pc.keys.val.length = pc.keys.length := rfl
        have : args.val.length = args.length := rfl
        omega
    · show ∀ e ∈ v1.val, _
      intro e he
      rw [hv1] at he
      rcases List.mem_append.mp he with h1 | h2
      · refine Or.inl ⟨h1, ?_⟩
        show entryKey v.val e = _
        rw [hv]; exact entryKey_append (hwf.keys e h1) _
      · simp only [List.mem_singleton] at h2
        subst h2
        refine Or.inr ⟨rfl, ?_, rfl⟩
        show entryKey v.val _ = _
        rw [hv]; exact entryKey_last _ _ _ hs hl

/-- `insert` keeps the table well formed and adds at most the entry for
what it is given. -/
theorem cache.ProgramCache.insert_spec (pc : cache.ProgramCache) (hwf : CacheWf pc)
    (program : cache.ProgramId) (args : Slice Term) (result : Term) :
    cache.ProgramCache.insert pc program args result ⦃ pc' =>
      CacheAdds pc pc' program args result ⦄div := by
  unfold cache.ProgramCache.insert
  dsimp only
  split
  · simp only [WP.dspec_ok]; exact CacheAdds.refl pc hwf program args result
  · step as ⟨i2, hi2⟩
    split
    · simp only [WP.dspec_ok]; exact CacheAdds.refl pc hwf program args result
    · rename_i hnmax
      have hlt : pc.entries.length < U32.max := by
        have : i2.val = U32.max := by
          rw [hi2]; simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
        scalar_tac
      step as ⟨i4, hi4⟩
      split
      · simp only [WP.dspec_ok]; exact CacheAdds.refl pc hwf program args result
      · rename_i hargs
        have hargs' : args.length ≤ U32.max := by
          have : i4.val = U32.max := by
            rw [hi4]; simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
          scalar_tac
        step as ⟨i6, hi6⟩
        have hi6v : i6.val = U32.max := by
          rw [hi6]; simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
        step as ⟨i8, hi8⟩
        split
        · simp only [WP.dspec_ok]; exact CacheAdds.refl pc hwf program args result
        · rename_i hkeys
          have hcap : pc.keys.length + args.length ≤ U32.max := by scalar_tac
          step as ⟨i11, hi11⟩
          split
          · step with cache.ProgramCache.grow_spec pc hwf as
              ⟨b, pc1, hwf1, he1, hk1, hm1, hb1, hb0⟩
            split
            · rename_i hbt
              have hpos := hb1 hbt
              have hlt1 : pc1.entries.length < U32.max := by rw [he1]; exact hlt
              have hcap1 : pc1.keys.length + args.length ≤ U32.max := by rw [hk1]; exact hcap
              apply WP.dspec_mono (cache.ProgramCache.insert_tail pc1 hwf1 program args result
                hpos hlt1 hcap1 cache.ProgramCache.insert_loop0
                (cache.ProgramCache.insert_loop0_spec pc1.keys.val args hcap1 _ 0#usize
                  (by simp) (by simp)))
              rintro pc' ⟨h1, h2, h3⟩
              refine ⟨h1, by rw [h2, hm1], ?_⟩
              intro e he
              rcases h3 e he with ⟨hm, hk⟩ | hnew
              · rw [he1] at hm; rw [hk1] at hk; exact Or.inl ⟨hm, hk⟩
              · exact Or.inr hnew
            · rename_i hbf
              simp only [WP.dspec_ok]
              have : pc1 = pc := hb0 (by simpa using hbf)
              rw [this]; exact CacheAdds.refl pc hwf program args result
          · rename_i hsmall
            have hpos : 0 < pc.slots.length := by scalar_tac
            exact cache.ProgramCache.insert_tail pc hwf program args result hpos hlt hcap
              cache.ProgramCache.insert_loop1
              (cache.ProgramCache.insert_loop1_spec pc.keys.val args hcap _ 0#usize
                (by simp) (by simp))

end pathos_compiled_checker
