module
public import CpcChecker.Runtime
public import Cpc.Logos
import all Cpc.Logos
public import Cpc.SmtEval
import all Cpc.SmtEval
public import PathosProofs.Runtime.Builtins
public import PathosProofs.Runtime.Lists
public import PathosProofs.Runtime.Strings
public import PathosProofs.Runtime.StringLits
public import PathosProofsCpc.Arith
public import PathosProofsCpc.StrOps

/-!
# `eo::extract` (CPC only)

`eo::extract` of a string or a binary, as `Lit::evaluate` computes it on
literals, against logos's `__eo_extract`. `builtin_literal` refuses a
string of more than `u32::MAX` code points (`extract_past_limit`) before
evaluating, so the indices that `evaluate_extract` casts to `u32` are
never cut.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-! ## `literals` on any number of handles -/

/-- The literal a node holds, if it is one. -/
def TermData.lit? : TermData → Option lit.Lit
  | TermData.Literal l => some l
  | _ => none

theorem TermData.lit?_some {d : TermData} {l : lit.Lit} (h : TermData.lit? d = some l) :
    d = TermData.Literal l := by
  cases d <;> simp_all [TermData.lit?]

theorem Store.literal_of_lit? (s : Store) (t : Term) (hlt : t.val < s.nodes.length) :
    Store.literal_of s t = ok (TermData.lit? s.nodes.val[t.val]!) := by
  rw [Store.literal_of_eq s t hlt]
  cases s.nodes.val[t.val]! <;> rfl

/-- `literals`'s loop from `i` on: the literals of the handles left, if
they all are, after those already read. -/
theorem Store.literals_loop_spec (s : Store) (args : Slice Term)
    (hlt : ∀ t ∈ args.val, t.val < s.nodes.length) (n : Nat) :
    ∀ (lits : alloc.vec.Vec lit.Lit) (all : Bool) (i : Std.Usize),
      args.length - i.val = n → i.val ≤ args.length → lits.length ≤ i.val →
      Store.literals_loop s args lits all i ⦃ r =>
        match (args.val.drop i.val).mapM (fun t => TermData.lit? s.nodes.val[t.val]!) with
        | some ls => r.2 = all ∧ r.1.val = lits.val ++ ls
        | none => r.2 = false ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lits all i hn hi hl
  rw [Store.literals_loop]
  split
  · rename_i hlt'
    have hi' : i.val < args.length := by scalar_tac
    step as ⟨t, ht⟩
    have hdrop : args.val.drop i.val = t :: args.val.drop (i.val + 1) := by
      rw [ht]; exact List.drop_eq_getElem_cons hi'
    have htl : t.val < s.nodes.length := hlt t (by rw [ht]; exact List.getElem_mem _)
    rw [Store.literal_of_lit? s t htl, hdrop]
    cases hd : TermData.lit? s.nodes.val[t.val]! with
    | some l =>
      simp only [Std.bind_ok]
      step with alloc.vec.Vec.push_spec lits l (by scalar_tac) as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ih _ (by scalar_tac) v1 all i2 rfl (by scalar_tac)
        (by simp [hv1]; scalar_tac))
      intro r hr
      rw [show i2.val = i.val + 1 by scalar_tac] at hr
      rw [List.mapM_cons, hd]
      cases hm : List.mapM (fun t => TermData.lit? s.nodes.val[t.val]!) (args.val.drop (i.val + 1))
        with
      | none => rw [hm] at hr; exact hr
      | some ls =>
        rw [hm] at hr
        obtain ⟨h1, h2⟩ := hr
        exact ⟨h1, by rw [h2, hv1]; simp⟩
    | none =>
      simp only [Std.bind_ok]
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ih _ (by scalar_tac) lits false i2 rfl (by scalar_tac) (by scalar_tac))
      intro r hr
      simp only [List.mapM_cons, hd]
      split at hr <;> simp_all
  · rename_i hge
    have : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]

/-- `literals` on three handles: their literals, if all three are. -/
theorem Store.literals_three (s : Store) (args : Slice Term) {a b c : Term}
    (hargs : args.val = [a, b, c]) (hla : a.val < s.nodes.length)
    (hlb : b.val < s.nodes.length) (hlc : c.val < s.nodes.length) :
    Store.literals s args ⦃ o =>
      match o with
      | some v => ∃ l1 l2 l3, v.val = [l1, l2, l3] ∧ s.nodes.val[a.val]! = TermData.Literal l1 ∧
          s.nodes.val[b.val]! = TermData.Literal l2 ∧ s.nodes.val[c.val]! = TermData.Literal l3
      | none => ¬ ((∃ l1, s.nodes.val[a.val]! = TermData.Literal l1) ∧
          (∃ l2, s.nodes.val[b.val]! = TermData.Literal l2) ∧
          (∃ l3, s.nodes.val[c.val]! = TermData.Literal l3)) ⦄ := by
  have hlt : ∀ t ∈ args.val, t.val < s.nodes.length := by
    intro t ht
    simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  unfold Store.literals
  step with Store.literals_loop_spec s args hlt _
    (alloc.vec.Vec.with_capacity lit.Lit (Slice.len args)) true 0#usize rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨lits, all, hr⟩
  simp only [hargs, List.drop_zero, List.mapM_cons, List.mapM_nil] at hr
  cases h1 : TermData.lit? s.nodes.val[a.val]! <;> cases h2 : TermData.lit? s.nodes.val[b.val]! <;>
    cases h3 : TermData.lit? s.nodes.val[c.val]! <;> simp only [h1, h2, h3] at hr <;>
    simp at hr
  all_goals first
    | (obtain ⟨rfl, hv⟩ := hr
       simp only [ite_true, WP.spec_ok]
       exact ⟨_, _, _, by simpa [alloc.vec.Vec.with_capacity] using hv, TermData.lit?_some h1,
         TermData.lit?_some h2, TermData.lit?_some h3⟩)
    | (subst hr
       simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
       rintro ⟨⟨l1, e1⟩, ⟨l2, e2⟩, ⟨l3, e3⟩⟩
       simp_all [TermData.lit?])

/-! ## The runtime's pieces -/

theorem integer_gt_spec (a b : num.Integer) :
    core.cmp.PartialOrd.gt.trait_default num.Integer.Insts.CoreCmpPartialOrdInteger a b =
      ok (decide (b.toInt < a.toInt)) := by
  simp only [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    core.cmp.PartialOrd.gt_body, num.Integer.partial_cmp_spec]
  rcases lt_trichotomy a.toInt b.toInt with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h]

theorem integer_ge_spec (a b : num.Integer) :
    core.cmp.PartialOrd.ge.trait_default num.Integer.Insts.CoreCmpPartialOrdInteger a b =
      ok (decide (b.toInt ≤ a.toInt)) := by
  simp only [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body, num.Integer.partial_cmp_spec]
  rcases lt_trichotomy a.toInt b.toInt with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h.le]

/-- The sign of an integer is negative exactly when it is. -/
theorem integer_sgn_neg (a : num.Integer) :
    ∃ r : Std.I32, num.Integer.sgn a = ok r ∧ (r < 0#i32 ↔ a.toInt < 0) := by
  obtain ⟨r, hr, hv⟩ := num.Integer.sgn_spec a
  refine ⟨r, hr, ?_⟩
  have key : r.val < 0 ↔ a.toInt < 0 := by
    rw [hv]
    rcases lt_trichotomy a.toInt 0 with h | h | h
    · simp [Int.sign_eq_neg_one_of_neg h, h]
    · simp [h]
    · simp [Int.sign_eq_one_of_pos h, not_lt.mpr h.le]
  constructor
  · intro h; exact key.mp (by scalar_tac)
  · intro h; have := key.mpr h; scalar_tac

/-- `substr`'s loop from `i` on: the characters from `start` on, `len` of
them, after the `i` already copied. -/
theorem substr_loop_spec (self : eostring.EoString) (start len : Std.Usize)
    (hs : start.val + len.val ≤ self.val.length) (n : Nat) :
    ∀ (v : alloc.vec.Vec Std.U32) (i : Std.Usize), len.val - i.val = n → i.val ≤ len.val →
      v.val = (self.val.drop start.val).take i.val →
      eostring.EoString.substr_loop self start len v i ⦃ r =>
        r.val = (self.val.drop start.val).take len.val ⦄ := by
  have hmax : self.val.length ≤ Usize.max := self.property
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v i hn hi hv
  rw [eostring.EoString.substr_loop]
  split
  · rename_i hlt
    have hlt' : i.val < len.val := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    have hvl : v.val.length = i.val := by
      rw [hv]; simp; omega
    step with alloc.vec.Vec.push_spec v c (by scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k, hk⟩
    apply ih _ (by scalar_tac) v1 k rfl (by scalar_tac)
    rw [hv1, hv, show k.val = i.val + 1 by scalar_tac, hc, List.take_add_one]
    congr 1
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    simp [hj]
  · rename_i hge
    have : i.val = len.val := by scalar_tac
    simp [hv, this]

theorem substr_spec (self : eostring.EoString) (start len : Std.Usize)
    (hs : start.val + len.val ≤ self.val.length) :
    eostring.EoString.substr self start len ⦃ r =>
      r.val = (self.val.drop start.val).take len.val ⦄ := by
  unfold eostring.EoString.substr
  step with substr_loop_spec self start len hs _ (alloc.vec.Vec.with_capacity Std.U32 len)
    0#usize rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨r, hr⟩
  simpa using hr

/-- The code points of a list of `u32`s as numbers, stored again: the same
list. -/
theorem Tree.strOf_map_val (l : List Std.U32) (hl : l.length ≤ Usize.max) :
    (Tree.strOf (l.map (fun c => c.val))).val = l := by
  have hok : Tree.okStr (l.map (fun c => c.val)) := by
    refine ⟨by simpa using hl, ?_⟩
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨u, _, rfl⟩ := hc
    exact u.hBounds
  rw [Tree.strOf_val _ hok, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro u _
  apply UScalar.eq_of_val_eq
  exact Tree.u32Wrap_val u.val u.hBounds

theorem Tree.u32Wrap_zero : Tree.u32Wrap 0 = 0#u32 := by
  apply UScalar.eq_of_val_eq
  rw [Tree.u32Wrap_val 0 (by norm_num)]; rfl

/-- Bits `low ..= high` of a binary the store holds. -/
theorem bv_extract_spec (b : bitvec.BitVec) (high low : Std.U32) (hlh : low.val ≤ high.val)
    (hh : high.val < b.size.val) :
    bitvec.BitVec.extract b high low ⦃ r => r = Tree.bvOf (high.val - low.val + 1 : Int)
      ((b.value.toInt / 2 ^ low.val) % 2 ^ (high.val - low.val + 1)) ⦄ := by
  unfold bitvec.BitVec.extract
  have hsz : b.size.val < 2 ^ 32 := b.size.hBounds
  step as ⟨d, hd⟩
  have hw : (core.num.U32.wrapping_add d 1#u32).val = high.val - low.val + 1 := by
    rw [core.num.U32.wrapping_add_val_eq]
    rw [hd, show UScalar.size UScalarTy.U32 = 2 ^ 32 by
      simp [UScalar.size_UScalarTyU32, U32.size_def, U32.numBits]]
    exact Nat.mod_eq_of_lt (by simp; omega)
  simp only [lift, Std.bind_ok, bitvec_pow2_spec]
  rw [num.Integer.euclidean_qr_spec _ _ (by simp [num.Integer.toInt_ofInt])]
  simp only [Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec, num.Integer.toInt_ofInt,
    Tree.bvOf, hw]
  change (ok (bitvec.BitVec.mk (core.num.U32.wrapping_add d 1#u32)
      (num.Integer.ofInt ((num.Integer.ofInt (b.value.toInt.ediv (2 ^ low.val))).toInt.emod
        (2 ^ (high.val - low.val + 1)))))) ⦃ r => r = _ ⦄
  simp only [WP.spec_ok, bitvec.BitVec.mk.injEq, num.Integer.toInt_ofInt]
  refine ⟨?_, rfl⟩
  apply UScalar.eq_of_val_eq
  rw [hw, Tree.u32Wrap_val _ (by omega)]
  omega

/-! ## `evaluate_extract` -/

theorem Tree.strOf_nil : Tree.strOf [] = alloc.vec.Vec.new Std.U32 := by
  apply alloc.vec.Vec.ext
  rw [Tree.strOf_val [] ⟨by simp, by simp⟩]
  rfl

/-- logos's substring, as a drop and a take. -/
theorem native_str_substr_eq (L : List Nat) (i n : Int) :
    Eo.native_str_substr L i n = (L.drop i.toNat).take
      (if i < 0 ∨ n ≤ 0 ∨ (L.length : Int) ≤ i then 0 else (min n (L.length - i)).toNat) := by
  unfold Eo.native_str_substr
  simp only [Eo.native_str_len]
  by_cases h : i < 0 ∨ n ≤ 0 ∨ (L.length : Int) ≤ i
  · rw [ite_eq_left h, ite_eq_left (by simpa [Int.ofNat_eq_natCast, or_assoc] using h)]
    simp
  · rw [ite_eq_right h, ite_eq_right (by simpa [Int.ofNat_eq_natCast, or_assoc] using h)]
    rfl

/-- The stored substring of a stored string's code points. -/
theorem strOf_substr (st : eostring.EoString) (i n : Int) :
    (Tree.strOf (Eo.native_str_substr (st.val.map (fun c => c.val)) i n)).val =
      (st.val.drop i.toNat).take
        (if i < 0 ∨ n ≤ 0 ∨ (st.val.length : Int) ≤ i then 0
          else (min n (st.val.length - i)).toNat) := by
  have hmax : st.val.length ≤ Usize.max := st.property
  rw [native_str_substr_eq, List.length_map, ← List.map_drop, ← List.map_take,
    Tree.strOf_map_val _ (by simp; omega)]

theorem evaluate_extract_str (st : eostring.EoString) (i j : num.Integer)
    (hlim : st.val.length ≤ 4294967295) :
    lit.Lit.evaluate_extract (lit.Lit.Str st) i j ⦃ o =>
      o = some (lit.Lit.Str (Tree.strOf (Eo.native_str_substr (st.val.map (fun c => c.val))
        i.toInt (j.toInt - i.toInt + 1)))) ⦄ := by
  have hlen : (alloc.vec.Vec.len st).val = st.val.length := by simp [alloc.vec.Vec.len]
  have hmin : ∀ x y : Std.Usize, (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
    intro x y
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  have hval : ∀ (x : alloc.vec.Vec Std.U32), x.val = (st.val.drop i.toInt.toNat).take
      (if i.toInt < 0 ∨ j.toInt - i.toInt + 1 ≤ 0 ∨ (st.val.length : Int) ≤ i.toInt then 0
        else (min (j.toInt - i.toInt + 1) (st.val.length - i.toInt)).toNat) →
      some (lit.Lit.Str x) = some (lit.Lit.Str (Tree.strOf (Eo.native_str_substr
        (st.val.map (fun c => c.val)) i.toInt (j.toInt - i.toInt + 1)))) := by
    intro x hx
    simp only [Option.some.injEq, lit.Lit.Str.injEq]
    apply alloc.vec.Vec.ext
    rw [hx, strOf_substr]
  have hgoal : ∀ (x : alloc.vec.Vec Std.U32), x.val = (st.val.drop i.toInt.toNat).take
      (if i.toInt < 0 ∨ j.toInt - i.toInt + 1 ≤ 0 ∨ (st.val.length : Int) ≤ i.toInt then 0
        else (min (j.toInt - i.toInt + 1) (st.val.length - i.toInt)).toNat) →
      (ok (some (lit.Lit.Str x)) : Result (Option lit.Lit)) ⦃ o =>
        o = some (lit.Lit.Str (Tree.strOf (Eo.native_str_substr (st.val.map (fun c => c.val))
          i.toInt (j.toInt - i.toInt + 1)))) ⦄ := by
    intro x hx
    simp only [WP.spec_ok]
    exact hval x hx
  unfold lit.Lit.evaluate_extract
  simp only [eostring.EoString.len, num.Integer.from_usize_spec, Std.bind_ok,
    eostring.EoString.from_code_points]
  obtain ⟨r1, hr1, hr1'⟩ := integer_sgn_neg i
  obtain ⟨r2, hr2, hr2'⟩ := integer_sgn_neg j
  obtain ⟨r3, hr3, hr3'⟩ := integer_sgn_zero (num.Integer.ofInt (alloc.vec.Vec.len st).val)
  rw [hlen] at hr3 hr3'
  rw [num.Integer.toInt_ofInt] at hr3'
  simp only [hr1, hr2, hr3, integer_gt_spec, integer_ge_spec, num.Integer.toInt_ofInt, Std.bind_ok,
    hlen]
  have hnew : (alloc.vec.Vec.new Std.U32).val = [] := rfl
  by_cases h1 : i.toInt < 0
  · simp only [hr1'.mpr h1, ite_true]
    exact hgoal _ (by simp [hnew, h1])
  simp only [show ¬ r1 < 0#i32 from fun h => h1 (hr1'.mp h), ite_false]
  by_cases h2 : j.toInt < 0
  · simp only [hr2'.mpr h2, ite_true]
    exact hgoal _ (by rw [hnew, ite_eq_left (Or.inr (Or.inl (by omega)))]; simp)
  simp only [show ¬ r2 < 0#i32 from fun h => h2 (hr2'.mp h), ite_false]
  by_cases h3 : (st.val.length : Int) < i.toInt
  · simp only [h3, decide_true, ite_true]
    exact hgoal _ (by rw [hnew, ite_eq_left (Or.inr (Or.inr (by omega)))]; simp)
  simp only [h3, decide_false, Bool.false_eq_true, ite_false]
  by_cases h4 : st.val.length = 0
  · simp only [show r3 = 0#i32 from hr3'.mpr (by rw [h4]; rfl), ite_true]
    exact hgoal _ (by rw [hnew, ite_eq_left (Or.inr (Or.inr (by omega)))]; simp)
  simp only [show ¬ r3 = 0#i32 from fun h => h4 (by have := hr3'.mp h; omega), ite_false]
  obtain ⟨u1, hu1, hu1v⟩ := num.Integer.to_u32_spec i
  rw [ite_eq_left ⟨by omega, by omega⟩] at hu1v
  simp only [hu1, Std.bind_ok]
  step as ⟨v1, hv1⟩
  have hv1' : (v1.val : Int) = i.toInt := by scalar_tac
  by_cases h5 : (st.val.length : Int) ≤ j.toInt
  · simp only [h5, decide_true, ite_true]
    step as ⟨v2, hv2⟩
    split
    · rename_i hge
      step as ⟨e1, he1⟩
      step as ⟨e2, he2⟩
      step as ⟨m1, hm1⟩
      step as ⟨m2, hm2⟩
      step as ⟨d, hd⟩
      step as ⟨m3, hm3⟩
      subst hm1 hm2 hm3
      have hd' := hd
      rw [hmin] at hd'
      step with substr_spec st (core.cmp.impls.OrdUsize.min v1 (alloc.vec.Vec.len st))
        (core.cmp.impls.OrdUsize.min e2 d) (by rw [hmin, hmin]; scalar_tac) as ⟨es, hes⟩
      rw [hmin, hmin] at hes
      apply hval es
      rw [hes, ite_eq_right (by scalar_tac),
        show min v1.val (alloc.vec.Vec.len st).val = i.toInt.toNat by scalar_tac]
      congr 1
      scalar_tac
    · rename_i hlt
      step as ⟨m1, hm1⟩
      step as ⟨m2, hm2⟩
      step as ⟨d, hd⟩
      step as ⟨m3, hm3⟩
      subst hm1 hm2 hm3
      step with substr_spec st (core.cmp.impls.OrdUsize.min v1 (alloc.vec.Vec.len st))
        (core.cmp.impls.OrdUsize.min 0#usize d) (by rw [hmin, hmin]; scalar_tac) as ⟨es, hes⟩
      rw [hmin, hmin] at hes
      apply hval es
      rw [hes, ite_eq_left (Or.inr (Or.inr (by scalar_tac)))]
      simp
  · simp only [h5, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨u2, hu2, hu2v⟩ := num.Integer.to_u32_spec j
    rw [ite_eq_left ⟨by omega, by omega⟩] at hu2v
    simp only [hu2, Std.bind_ok]
    split
    · rename_i hge
      step as ⟨e1, he1⟩
      step as ⟨e2, he2⟩
      step as ⟨m1, hm1⟩
      step as ⟨m2, hm2⟩
      step as ⟨d, hd⟩
      step as ⟨m3, hm3⟩
      subst hm1 hm2 hm3
      have hd' := hd
      rw [hmin] at hd'
      step with substr_spec st (core.cmp.impls.OrdUsize.min v1 (alloc.vec.Vec.len st))
        (core.cmp.impls.OrdUsize.min e2 d) (by rw [hmin, hmin]; scalar_tac) as ⟨es, hes⟩
      rw [hmin, hmin] at hes
      apply hval es
      rw [hes, ite_eq_right (by scalar_tac),
        show min v1.val (alloc.vec.Vec.len st).val = i.toInt.toNat by scalar_tac]
      congr 1
      scalar_tac
    · rename_i hlt
      step as ⟨m1, hm1⟩
      step as ⟨m2, hm2⟩
      step as ⟨d, hd⟩
      step as ⟨m3, hm3⟩
      subst hm1 hm2 hm3
      have hd' := hd
      rw [hmin] at hd'
      step with substr_spec st (core.cmp.impls.OrdUsize.min v1 (alloc.vec.Vec.len st))
        (core.cmp.impls.OrdUsize.min 0#usize d) (by rw [hmin, hmin]; scalar_tac) as ⟨es, hes⟩
      rw [hmin, hmin] at hes
      apply hval es
      rw [hes, ite_eq_left (Or.inr (Or.inl (by scalar_tac)))]
      simp

/-- logos's `eo::extract` of a binary of width `w` and value `n`, as the
binary the runtime stores. -/
noncomputable def binExtract (w n i j : Int) : bitvec.BitVec :=
  if i < 0 ∨ (if j < w then j else w - 1) - i < 0 then Tree.bvOf 0 0
  else Tree.bvOf ((if j < w then j else w - 1) - i + 1)
    ((n / 2 ^ i.toNat) % 2 ^ ((if j < w then j else w - 1) - i + 1).toNat)

theorem evaluate_extract_bin (b : bitvec.BitVec) (i j : num.Integer) :
    lit.Lit.evaluate_extract (lit.Lit.Binary b) i j ⦃ o =>
      o = some (lit.Lit.Binary (binExtract b.size.val b.value.toInt i.toInt j.toInt)) ⦄ := by
  have hsz : b.size.val < 2 ^ 32 := b.size.hBounds
  have hbin : ∀ bv : bitvec.BitVec, lit.Lit.bitvec kind.LitKind.Binary bv = ok (lit.Lit.Binary bv) := by
    intro bv
    simp [lit.Lit.bitvec, kind.LitKind.Insts.CoreCmpPartialEqLitKind.eq, kind.LitKind.read_discriminant]
  have hzero : bitvec.BitVec.zero 0#u32 = ok (Tree.bvOf 0 0) := by
    simp [bitvec.BitVec.zero, num.Integer.zero_spec, Tree.bvOf, Tree.u32Wrap_zero]
  unfold lit.Lit.evaluate_extract
  simp only [lit.Lit.kind, bitvec.BitVec.impl.size, num.Integer.from_u32_spec, Std.bind_ok, hzero,
    hbin]
  obtain ⟨r1, hr1, hr1'⟩ := integer_sgn_neg i
  obtain ⟨r2, hr2, hr2'⟩ := integer_sgn_neg j
  obtain ⟨r3, hr3, hr3'⟩ := integer_sgn_zero (num.Integer.ofInt b.size.val)
  rw [num.Integer.toInt_ofInt] at hr3'
  simp only [hr1, hr2, hr3, integer_ge_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  by_cases h1 : i.toInt < 0
  · simp only [hr1'.mpr h1, ite_true, WP.spec_ok, binExtract, ite_eq_left (Or.inl h1)]
  simp only [show ¬ r1 < 0#i32 from fun h => h1 (hr1'.mp h), ite_false]
  by_cases h2 : j.toInt < 0
  · simp only [hr2'.mpr h2, ite_true, WP.spec_ok, binExtract]
    rw [ite_eq_left (Or.inr (by split <;> omega))]
  simp only [show ¬ r2 < 0#i32 from fun h => h2 (hr2'.mp h), ite_false]
  by_cases h3 : (b.size.val : Int) ≤ i.toInt
  · simp only [h3, decide_true, ite_true, WP.spec_ok, binExtract]
    rw [ite_eq_left (Or.inr (by split <;> omega))]
  simp only [h3, decide_false, Bool.false_eq_true, ite_false]
  by_cases h4 : b.size.val = 0
  · exfalso; omega
  simp only [show ¬ r3 = 0#i32 from fun h => h4 (by have := hr3'.mp h; omega), ite_false]
  obtain ⟨u1, hu1, hu1v⟩ := num.Integer.to_u32_spec i
  rw [ite_eq_left ⟨by omega, by omega⟩] at hu1v
  simp only [hu1, Std.bind_ok]
  have hfinal : ∀ v2 : Std.U32,
      (v2.val : Int) = (if j.toInt < b.size.val then j.toInt else b.size.val - 1) →
      (if u1 > v2 then ok (some (lit.Lit.Binary (Tree.bvOf 0 0)))
        else do
          let bv ← bitvec.BitVec.extract b v2 u1
          ok (some (lit.Lit.Binary bv))) ⦃ o =>
        o = some (lit.Lit.Binary (binExtract b.size.val b.value.toInt i.toInt j.toInt)) ⦄ := by
    intro v2 hv2v
    by_cases h6 : u1 > v2
    · simp only [h6, ite_true, WP.spec_ok, binExtract]
      rw [ite_eq_left (Or.inr (by rw [← hv2v]; scalar_tac))]
    · simp only [h6, ite_false]
      step with bv_extract_spec b v2 u1 (by scalar_tac) (by split at hv2v <;> scalar_tac)
        as ⟨bv, hbv⟩
      simp only [Option.some.injEq, lit.Lit.Binary.injEq, hbv,
        binExtract]
      rw [ite_eq_right (by rw [← hv2v]; scalar_tac), ← hv2v]
      have e1 : (v2.val : Int) - u1.val + 1 = (v2.val : Int) - i.toInt + 1 := by omega
      have e3 : v2.val - u1.val + 1 = ((v2.val : Int) - i.toInt + 1).toNat := by scalar_tac
      have e2 : u1.val = i.toInt.toNat := by omega
      rw [e1, e3, e2]
  by_cases h5 : (b.size.val : Int) ≤ j.toInt
  · simp only [h5, decide_true, ite_true]
    step as ⟨v2, hv2⟩
    exact hfinal v2 (by rw [ite_eq_right (by omega)]; scalar_tac)
  · simp only [h5, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨u2, hu2, hu2v⟩ := num.Integer.to_u32_spec j
    rw [ite_eq_left ⟨by omega, by omega⟩] at hu2v
    simp only [hu2, Std.bind_ok]
    exact hfinal u2 (by rw [ite_eq_left (by omega)]; exact hu2v)

/-! ## logos's `__eo_extract` -/

theorem eo_extract_str (s1 : List Nat) (i j : Int) :
    Eo.__eo_extract (Eo.Term.String s1) (Eo.Term.Numeral i) (Eo.Term.Numeral j) =
      Eo.Term.String (Eo.native_str_substr s1 i (j - i + 1)) := by
  simp only [Eo.__eo_extract, SmtEval.native_zplus, SmtEval.native_zneg]
  congr 2

theorem okStr_substr {s1 : List Nat} (hok : Tree.okStr s1) (i n : Int) :
    Tree.okStr (Eo.native_str_substr s1 i n) := by
  rw [native_str_substr_eq]
  refine ⟨?_, ?_⟩
  · have := hok.1
    simp only [List.length_take, List.length_drop]
    omega
  · intro c hc
    exact hok.2 c (List.mem_of_mem_drop (List.mem_of_mem_take hc))

theorem eo_extract_bin {w n : Int} (hok : Tree.okBv w n) (i j : Int) :
    ∃ w' n', binExtract w n i j = Tree.bvOf w' n' ∧ Tree.okBv w' n' ∧
      Eo.__eo_extract (Eo.Term.Binary w n) (Eo.Term.Numeral i) (Eo.Term.Numeral j) =
        Eo.Term.Binary w' n' := by
  obtain ⟨hw0, hw1, hn0, hn1⟩ := hok
  have key : ∀ v1 : Int, v1 < w →
      ∃ w' n', (if i < 0 ∨ v1 - i < 0 then Tree.bvOf 0 0
          else Tree.bvOf (v1 - i + 1) (n / 2 ^ i.toNat % 2 ^ (v1 - i + 1).toNat)) =
          Tree.bvOf w' n' ∧ Tree.okBv w' n' ∧
        (if (decide (i < 0) || decide (v1 + -i < 0)) = true then Eo.Term.Binary 0 0
          else if decide (0 ≤ v1 + -i + 1) = true then
            Eo.Term.Binary (v1 + -i + 1)
              (n / SmtEval.native_int_pow2 i % SmtEval.native_int_pow2 (v1 + -i + 1))
          else Eo.Term.Stuck) = Eo.Term.Binary w' n' := by
    intro v1 hv1lt
    by_cases hc : i < 0 ∨ v1 - i < 0
    · rw [ite_eq_left hc]
      refine ⟨0, 0, rfl, ⟨le_rfl, by norm_num, le_rfl, by norm_num⟩, ?_⟩
      rw [ite_eq_left (by simp; omega)]
    · rw [ite_eq_right hc]
      push Not at hc
      have hpos : (0 : Int) < 2 ^ (v1 - i + 1).toNat := by positivity
      refine ⟨_, _, rfl, ⟨by omega, by omega, Int.emod_nonneg _ hpos.ne',
        Int.emod_lt_of_pos _ hpos⟩, ?_⟩
      rw [ite_eq_right (by simp; omega)]
      have hw' : v1 + -i + 1 = v1 - i + 1 := by omega
      have hp1 : SmtEval.native_int_pow2 i = 2 ^ i.toNat := by
        simp [SmtEval.native_int_pow2, SmtEval.native_zexp_total, show ¬ i < 0 by omega]
      have hp2 : SmtEval.native_int_pow2 (v1 - i + 1) = 2 ^ (v1 - i + 1).toNat := by
        simp [SmtEval.native_int_pow2, SmtEval.native_zexp_total, show ¬ (v1 - i + 1) < 0 by omega]
      rw [hw', ite_eq_left (by simp; omega), hp1, hp2]
  unfold binExtract
  simp only [Eo.__eo_extract, Eo.__eo_mk_binary, SmtEval.native_ite, SmtEval.native_or,
    SmtEval.native_zlt, SmtEval.native_zplus, SmtEval.native_zneg, SmtEval.native_zleq,
    SmtEval.native_mod_total, SmtEval.native_binary_extract, SmtEval.native_div_total]
  by_cases hj : j < w
  · simp only [hj, decide_true, ite_true]
    exact key j hj
  · simp only [hj, decide_false, Bool.false_eq_true, ite_false]
    exact key (w - 1) (by omega)

/-! ## The runtime's limit and `builtin_literal` for `eo::extract` -/

theorem extract_past_limit_spec (args : Slice lit.Lit) {l : lit.Lit} {rest : List lit.Lit}
    (hargs : args.val = l :: rest) :
    lit.Lit.extract_past_limit args = ok (match l with
      | lit.Lit.Str st => decide (4294967295 < st.val.length)
      | _ => false) := by
  unfold lit.Lit.extract_past_limit
  have hne : core.slice.Slice.is_empty args = ok false := by
    simp [core.slice.Slice.is_empty, hargs]
  have h0 : Slice.index_usize args 0#usize = ok l := by simp [Slice.index_usize, hargs]
  simp only [hne, h0, Std.bind_ok, Bool.false_eq_true, ite_false]
  cases l <;> simp [eostring.EoString.len, alloc.vec.Vec.len, lift, core.num.U32.MAX]
  simp [U32.rMax]

/-- `builtin_literal` for `eo::extract`: the limit on strings, then the
literals evaluated. -/
theorem Store.builtin_literal_extract (s : Store) (args : Slice Term) :
    Store.builtin_literal s kind.EvalOp.Extract args = (do
      let o ← Store.literals s args
      match o with
      | none =>
        let t ← Store.stuck s
        ok (core.result.Result.Ok t, s)
      | some lits =>
        let b1 ← lit.Lit.extract_past_limit (alloc.vec.Vec.deref lits)
        if b1 then ok (core.result.Result.Err CheckError.Limit, s)
        else
          let o1 ← lit.Lit.evaluate kind.EvalOp.Extract (alloc.vec.Vec.deref lits)
          match o1 with
          | none =>
            let t ← Store.stuck s
            ok (core.result.Result.Ok t, s)
          | some literal => Store.literal s literal) := by
  have e1 : kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq kind.EvalOp.Extract kind.EvalOp.Extract =
      ok true := by
    simp [kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq]
  have e2 : kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq kind.EvalOp.Extract kind.EvalOp.Concat =
      ok false := by
    simp [kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq, kind.EvalOp.read_discriminant]
  unfold Store.builtin_literal
  simp only [Store.builtin_boolean_other s kind.EvalOp.Extract args rfl, e1, e2, Std.bind_ok,
    lit.Lit.result_past_bits_other kind.EvalOp.Extract _ _ rfl, Bool.false_eq_true, ite_false,
    ite_true]
  rfl

/-! ## `Lit::evaluate` and the builtin -/

/-- What `Lit::evaluate` gives for `eo::extract` on three literals that
stand for terms. -/
noncomputable def extractLit : lit.Lit → lit.Lit → lit.Lit → Option lit.Lit
  | lit.Lit.Str a, lit.Lit.Numeral i, lit.Lit.Numeral j =>
    some (lit.Lit.Str (Tree.strOf (Eo.native_str_substr (a.val.map (fun c => c.val)) i.toInt
      (j.toInt - i.toInt + 1))))
  | lit.Lit.Binary b, lit.Lit.Numeral i, lit.Lit.Numeral j =>
    some (lit.Lit.Binary (binExtract b.size.val b.value.toInt i.toInt j.toInt))
  | _, _, _ => none

theorem lit_evaluate_extract (args : Slice lit.Lit) {l1 l2 l3 : lit.Lit}
    (hargs : args.val = [l1, l2, l3]) (ht1 : TermLit l1) (ht2 : TermLit l2) (ht3 : TermLit l3)
    (hlim : ∀ st, l1 = lit.Lit.Str st → st.val.length ≤ 4294967295) :
    lit.Lit.evaluate kind.EvalOp.Extract args ⦃ o => o = extractLit l1 l2 l3 ⦄ := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have h0 : Slice.index_usize args 0#usize = ok l1 := by simp [Slice.index_usize, hargs]
  have h1 : Slice.index_usize args 1#usize = ok l2 := by simp [Slice.index_usize, hargs]
  have h2 : Slice.index_usize args 2#usize = ok l3 := by simp [Slice.index_usize, hargs]
  have hne : core.slice.Slice.is_empty args = ok false := by
    simp [core.slice.Slice.is_empty, hargs]
  unfold lit.Lit.evaluate
  simp only [hne, h0, Std.bind_ok, Bool.false_eq_true, ite_false, ite_true]
  simp only [lit.Lit.int_arg, lit.Lit.arg, hlen, h1, h2, Std.bind_ok,
    show (1#usize : Std.Usize) < 3#usize by decide, show (2#usize : Std.Usize) < 3#usize by decide,
    ite_true]
  cases l1 <;> simp only [TermLit] at ht1 <;>
    cases l2 <;> simp only [TermLit] at ht2 <;>
    cases l3 <;> simp only [TermLit] at ht3 <;>
    simp only [lit.Lit.kind, lit.Lit.as_int, Std.bind_ok, extractLit,
      WP.spec_ok] <;>
    first
    | (simp [lit.Lit.evaluate_extract]; done)
    | exact evaluate_extract_str _ _ _ (hlim _ rfl)
    | exact evaluate_extract_bin _ _ _

/-- `eo::extract` on handles of three terms: logos's `__eo_extract`, or the
limit on strings. -/
theorem Store.builtin_spec_extract (s : Store) (args : Slice Term) {a b c : Term}
    {x y z : Eo.Term} (hargs : args.val = [a, b, c]) (ha : s.Rep a x) (hb : s.Rep b y)
    (hc : s.Rep c z) (hinv : s.Inv) (h64 : Platform64) :
    Store.builtin_core s kind.EvalOp.Extract args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_extract x y z)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
  have htakes : Store.takes kind.EvalOp.Extract 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  unfold Store.builtin_core
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, h0]
    unfold Store.builtin_strict
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    have hstuck : x = Eo.Term.Stuck ∨ y = Eo.Term.Stuck ∨ z = Eo.Term.Stuck →
        Eo.__eo_extract x y z = Eo.Term.Stuck := by
      intro h
      unfold Eo.__eo_extract
      rcases h with rfl | rfl | rfl <;> split <;> simp_all
    by_cases hany : x = Eo.Term.Stuck ∨ y = Eo.Term.Stuck ∨ z = Eo.Term.Stuck
    · have hd : (decide (x = Eo.Term.Stuck) || decide (y = Eo.Term.Stuck) ||
          decide (z = Eo.Term.Stuck)) = true := by
        rcases hany with h | h | h <;> simp [h]
      simp only [hd, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      rw [hstuck hany]; exact hinv.rep_stuck
    push Not at hany
    obtain ⟨hx, hy, hz⟩ := hany
    simp only [hx, hy, hz, decide_false, Bool.or_false, Bool.false_eq_true, ite_false,
      kind.EvalOp.is_list_op, Std.bind_ok]
    rw [Store.builtin_literal_extract]
    step with Store.literals_three s args hargs ha.lt hb.lt hc.lt as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_extract x y z = Eo.Term.Stuck := by
        unfold Eo.__eo_extract
        split
        · exact absurd ⟨⟨_, Store.rep_string_data ha⟩, ⟨_, Store.rep_numeral_data hb⟩,
            ⟨_, Store.rep_numeral_data hc⟩⟩ ho
        · exact absurd ⟨⟨_, Store.rep_binary_data ha⟩, ⟨_, Store.rep_numeral_data hb⟩,
            ⟨_, Store.rep_numeral_data hc⟩⟩ ho
        · rfl
      rw [this]; exact hinv.rep_stuck
    | some v =>
      obtain ⟨l1, l2, l3, hv, hd1, hd2, hd3⟩ := ho
      simp only
      have hspec := extract_past_limit_spec (alloc.vec.Vec.deref v) (l := l1) (rest := [l2, l3])
        (by simp [alloc.vec.Vec.deref, hv])
      by_cases hlong : ∃ st, l1 = lit.Lit.Str st ∧ 4294967295 < st.val.length
      · obtain ⟨st, rfl, hl⟩ := hlong
        have hpast : lit.Lit.extract_past_limit (alloc.vec.Vec.deref v) = ok true := by
          rw [hspec]; simp [hl]
        simp only [hpast, Std.bind_ok, ite_true, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, trivial⟩
      have hlim : ∀ st, l1 = lit.Lit.Str st → st.val.length ≤ 4294967295 := by
        intro st h
        by_contra h'
        exact hlong ⟨st, h, by omega⟩
      have hpast : lit.Lit.extract_past_limit (alloc.vec.Vec.deref v) = ok false := by
        rw [hspec]
        cases l1 <;> simp only
        rename_i st
        simpa using hlim st rfl
      simp only [hpast, Std.bind_ok, Bool.false_eq_true, ite_false]
      have hx' := Store.rep_lit ha hd1
      have hy' := Store.rep_lit hb hd2
      have hz' := Store.rep_lit hc hd3
      have ht1 : TermLit l1 := by
        rcases hx' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;>
          trivial
      have ht2 : TermLit l2 := by
        rcases hy' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;>
          trivial
      have ht3 : TermLit l3 := by
        rcases hz' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;>
          trivial
      step with lit_evaluate_extract (alloc.vec.Vec.deref v) (l1 := l1) (l2 := l2) (l3 := l3)
        (by simp [alloc.vec.Vec.deref, hv]) ht1 ht2 ht3 hlim as ⟨o1, ho1⟩
      subst ho1
      have hnum : ∀ {t : Term} {w : Eo.Term} {l : lit.Lit}, s.Rep t w →
          s.nodes.val[t.val]! = TermData.Literal l →
          (∃ i, w = Eo.Term.Numeral i ∧ l = lit.Lit.Numeral (num.Integer.ofInt i)) ∨
            (extractLit l1 l2 l3 = none ∧ Eo.__eo_extract x y z = Eo.Term.Stuck) ∨ True := by
        intros; exact Or.inr (Or.inr trivial)
      clear hnum
      rcases hx' with ⟨b1, rfl, rfl⟩ | ⟨i1, rfl, rfl⟩ | ⟨q1, rfl, rfl⟩ | ⟨s1, rfl, rfl⟩ |
          ⟨w1, n1, rfl, rfl, hok1⟩
      · simp only [extractLit, Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_extract] using hinv.rep_stuck⟩
      · simp only [extractLit, Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_extract] using hinv.rep_stuck⟩
      · simp only [extractLit, Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_extract] using hinv.rep_stuck⟩
      · rcases hy' with ⟨_, rfl, rfl⟩ | ⟨i2, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
            ⟨_, _, rfl, rfl, _⟩ <;>
          rcases hz' with ⟨_, rfl, rfl⟩ | ⟨i3, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
            ⟨_, _, rfl, rfl, _⟩ <;>
          first
          | (simp only [extractLit, Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
             exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_extract] using hinv.rep_stuck⟩)
          | (have hok : Tree.okStr s1 := by
               have he := ha.2
               simpa [Embed.embedded_emb_Term, Embed.emb_Term] using he
             simp only [extractLit, Store.rep_string_chars ha, num.Integer.toInt_ofInt,
               eo_extract_str]
             exact Store.literal_string_spec s _ (okStr_substr hok _ _) hinv h64)
      · rcases hy' with ⟨_, rfl, rfl⟩ | ⟨i2, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
            ⟨_, _, rfl, rfl, _⟩ <;>
          rcases hz' with ⟨_, rfl, rfl⟩ | ⟨i3, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
            ⟨_, _, rfl, rfl, _⟩ <;>
          first
          | (simp only [extractLit, Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
             exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_extract] using hinv.rep_stuck⟩)
          | (obtain ⟨w', n', hbx, hokx, hex⟩ := eo_extract_bin hok1 i2 i3
             have hw1 : ((Tree.bvOf w1 n1).size.val : Int) = w1 := Tree.bvW_bvOf w1 n1 hok1
             simp only [extractLit, num.Integer.toInt_ofInt, hw1]
             simp only [Tree.bvOf, num.Integer.toInt_ofInt] at hbx ⊢
             rw [hbx, hex]
             exact Store.literal_binary_spec s w' n' hokx hinv h64)

end pathos_compiled_checker
