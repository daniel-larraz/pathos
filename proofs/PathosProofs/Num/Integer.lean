module
public import PathosProofs.Num.Nat
public import Mathlib.Data.Int.Bitwise

/-!
# `Integer` in `num.rs`

What the functions of `num.Integer` compute, read with `Integer.toInt`:
each returns `ok` of `Integer.ofInt` of the value, the statements that
`Trusted.lean` once assumed. A sign and a bijective list of limbs
(`Num/Defs.lean`) stand for exactly one integer each, so these are
equalities of Rust values.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

namespace num


theorem Integer.eq_ofInt_iff (r : Integer) (z : Int) : r = Integer.ofInt z ↔ r.toInt = z := by
  constructor
  · intro h; rw [h, Integer.toInt_ofInt]
  · intro h; rw [← h, Integer.ofInt_toInt]

theorem Integer.toInt_mk (s : Bool) (m : Limbs) :
    (Integer.mk s m).toInt = if s then Int.negSucc m.bij else (m.bij : Int) := rfl

@[step] theorem int_abs_spec (a : Integer) : int_abs a ⦃ r => r.val = a.toInt.natAbs ⦄ := by
  unfold int_abs
  split <;> step* <;> simp_all [Integer.toInt]

@[step] theorem int_nat_spec (a : Integer) : int_nat a ⦃ r => r.val = a.mag.bij ⦄ := by
  unfold int_nat; step*

@[step] theorem int_of_abs_spec (neg : Bool) (a : Limbs) :
    int_of_abs neg a ⦃ r => r = Integer.ofInt (if neg then -(a.val : Int) else a.val) ⦄ := by
  unfold int_of_abs
  step*
  · have := b_post.mp ‹_›; subst this
    rw [Integer.eq_ofInt_iff, Integer.toInt_mk]; simp_all
  · have := (Limbs.Trim.eq_nil_iff t_post1).not.mp (fun h => ‹¬b = true› (b_post.mpr h))
    simp; omega
  · have := (Limbs.Trim.eq_nil_iff t_post1).not.mp (fun h => ‹¬b = true› (b_post.mpr h))
    rw [Integer.eq_ofInt_iff, Integer.toInt_mk]; simp only [if_true, Int.negSucc_eq]; omega
  · rw [Integer.eq_ofInt_iff, Integer.toInt_mk]; simp_all

@[step] theorem int_of_nat_spec (neg : Bool) (a : Limbs) :
    int_of_nat neg a ⦃ r => r = Integer.ofInt (if neg then Int.negSucc a.val else a.val) ⦄ := by
  unfold int_of_nat
  step*
  rw [Integer.eq_ofInt_iff, Integer.toInt_mk]
  simp_all

theorem eq_ok_of_spec {α} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  obtain ⟨r, hr, rfl⟩ := spec_returns h; exact hr

theorem Integer.clone_spec (a : Integer) :
    Integer.Insts.CoreCloneClone.clone a = ok a := by
  unfold Integer.Insts.CoreCloneClone.clone
  simp [lift, Limbs.clone_eq, core.clone.impls.CloneBool.clone]

theorem Integer.eq_wp (a b : Integer) :
    Integer.Insts.CoreCmpPartialEqInteger.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold Integer.Insts.CoreCmpPartialEqInteger.eq Limbs.Insts.CoreCmpPartialEqLimbs.eq
  obtain ⟨s, m⟩ := a; obtain ⟨t, n⟩ := b
  split <;> step* <;> simp_all

theorem Integer.eq_spec (a b : Integer) :
    Integer.Insts.CoreCmpPartialEqInteger.eq a b = ok (decide (a.toInt = b.toInt)) := by
  apply eq_ok_of_spec
  have := Integer.eq_wp a b
  obtain ⟨r, hr, h⟩ := spec_returns this
  rw [hr]; simp only [WP.spec_ok]
  by_cases hab : a = b
  · subst hab; simp_all
  · have : a.toInt ≠ b.toInt := fun h' => hab (Integer.toInt_inj.mp h')
    cases r <;> simp_all

theorem compare_congr {α β} [LinearOrder α] [LinearOrder β] (a b : α) (c d : β)
    (h1 : a < b ↔ c < d) (h2 : a = b ↔ c = d) : compare a b = compare c d := by
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (h1.mp h)]
  · rw [compare_eq_iff_eq.mpr h, compare_eq_iff_eq.mpr (h2.mp h)]
  · have : d < c := by
      rcases lt_trichotomy c d with h' | h' | h'
      · exact absurd (h1.mpr h') (not_lt.mpr h.le)
      · exact absurd (h2.mpr h') (ne_of_gt h)
      · exact h'
    rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr this]

@[step] theorem int_cmp_spec (a b : Integer) : int_cmp a b ⦃ o => o = compare a.toInt b.toInt ⦄ := by
  unfold int_cmp
  obtain ⟨s, m⟩ := a; obtain ⟨t, n⟩ := b
  cases s <;> cases t <;> simp only [Integer.toInt_mk] <;> step* <;> simp_all
  · exact compare_congr _ _ _ _ ⟨fun h => by omega, fun h => by omega⟩
      ⟨fun h => by omega, fun h => by omega⟩
  · exact (compare_gt_iff_gt.mpr (by simp only [Int.negSucc_eq]; omega)).symm
  · exact (compare_lt_iff_lt.mpr (by simp only [Int.negSucc_eq]; omega)).symm
  · exact compare_congr _ _ _ _ ⟨fun h => by simp only [Int.negSucc_eq]; omega,
      fun h => by simp only [Int.negSucc_eq] at h; omega⟩
      ⟨fun h => by rw [h], fun h => by simp only [Int.negSucc_eq] at h; omega⟩

theorem Integer.partial_cmp_spec (a b : Integer) :
    Integer.Insts.CoreCmpPartialOrdInteger.partial_cmp a b
      = ok (some (compare a.toInt b.toInt)) := by
  apply eq_ok_of_spec
  unfold Integer.Insts.CoreCmpPartialOrdInteger.partial_cmp Integer.Insts.CoreCmpOrd.cmp
  step*

theorem Integer.hash_code_spec (a : Integer) : ∃ h, Integer.hash_code a = ok h := by
  unfold Integer.hash_code
  split <;> simp only [bind_ok] <;> exact hash_limbs_ok _ _

theorem Integer.zero_spec : Integer.zero = ok (Integer.ofInt 0) := by
  rw [Integer.zero]; congr 1; rw [Integer.eq_ofInt_iff]; rfl

theorem Integer.one_spec : Integer.one = ok (Integer.ofInt 1) := by
  apply eq_ok_of_spec; rw [Integer.one]; step*
  rw [Integer.eq_ofInt_iff]; subst l_post; simp [Integer.toInt]

theorem Integer.from_u32_spec (v : Std.U32) :
    Integer.Insts.CoreConvertFromU32.from v = ok (Integer.ofInt v.val) := by
  apply eq_ok_of_spec
  unfold Integer.Insts.CoreConvertFromU32.from
  split
  · rw [Integer.zero_spec]; simp_all
  · step*
    rw [Integer.eq_ofInt_iff]; subst l_post; simp [Integer.toInt]; omega

theorem Integer.from_u64_wp (v : Std.U64) :
    Integer.Insts.CoreConvertFromU64.from v ⦃ r => r = Integer.ofInt v.val ⦄ := by
  unfold Integer.Insts.CoreConvertFromU64.from
  step*
  subst_vars
  congr 1
  simp only [Limbs.val_cons, Limbs.val_nil, UScalar.cast_val_eq, UScalarTy.numBits,
    Nat.shiftRight_eq_div_pow, ite_false, Bool.false_eq_true] at *
  rw [i1_post]
  have := v.hBounds
  simp only [UScalarTy.numBits] at this
  omega

theorem Integer.from_usize_spec (v : Std.Usize) :
    Integer.Insts.CoreConvertFromUsize.from v = ok (Integer.ofInt v.val) := by
  apply eq_ok_of_spec
  unfold Integer.Insts.CoreConvertFromUsize.from
  simp only [lift, bind_ok]
  have := Integer.from_u64_wp (UScalar.cast .U64 v)
  have hv : (UScalar.cast UScalarTy.U64 v).val = v.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    have h1 := v.hBounds
    have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
      (by simp only [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega)
    exact Nat.mod_eq_of_lt (by omega)
  rw [hv] at this; exact this

theorem Integer.toInt_nonneg_iff (a : Integer) : 0 ≤ a.toInt ↔ a.negative = false := by
  obtain ⟨s, m⟩ := a; cases s <;> simp [Integer.toInt_mk, Int.negSucc_eq] <;> omega

theorem Integer.sgn_spec (a : Integer) :
    ∃ r : Std.I32, Integer.sgn a = ok r ∧ r.val = Int.sign a.toInt := by
  unfold Integer.sgn
  obtain ⟨s, m⟩ := a
  cases s
  · simp only [Bool.false_eq_true, ite_false, Integer.toInt_mk]
    obtain ⟨b, hb, hb'⟩ := spec_returns (is_nil_spec m)
    rw [hb]; simp only [bind_ok]
    cases m with
    | Nil => simp_all
    | Cons d r =>
      have : b = false := by simp_all
      subst this
      simp only [Bool.false_eq_true, ite_false, exists_eq_left', Limbs.bij_cons]
      rw [Int.sign_eq_one_of_pos (by omega)]; exact ⟨_, rfl, by simp⟩
  · simp [Integer.toInt_mk]

theorem int_val_natAbs_neg (a : Integer) (h : a.negative = true) : a.toInt = -(a.toInt.natAbs : Int) := by
  obtain ⟨s, m⟩ := a; subst h
  simp only [Integer.toInt_mk, ite_true, Int.natAbs_negSucc]; rw [Int.negSucc_eq]; push_cast; ring

theorem int_val_natAbs_pos (a : Integer) (h : a.negative = false) : a.toInt = (a.toInt.natAbs : Int) := by
  obtain ⟨s, m⟩ := a; subst h; simp [Integer.toInt_mk]

@[step] theorem Integer.neg_wp (a : Integer) : Integer.neg a ⦃ r => r = Integer.ofInt (-a.toInt) ⦄ := by
  unfold Integer.neg
  step*
  cases h : a.negative
  · rw [int_val_natAbs_pos a h]; simp_all
  · rw [int_val_natAbs_neg a h]; simp_all

theorem Integer.neg_spec (a : Integer) : Integer.neg a = ok (Integer.ofInt (-a.toInt)) :=
  eq_ok_of_spec (Integer.neg_wp a)

theorem Integer.toInt_sign (x : Integer) :
    x.toInt = if x.negative then -(x.toInt.natAbs : Int) else (x.toInt.natAbs : Int) := by
  cases h : x.negative
  · simp only [Bool.false_eq_true, ite_false]; exact int_val_natAbs_pos x h
  · simp only [ite_true]; exact int_val_natAbs_neg x h

theorem Integer.natAbs_pos_of_neg (x : Integer) (h : x.negative = true) : 0 < x.toInt.natAbs := by
  obtain ⟨s, m⟩ := x; subst h; simp [Integer.toInt_mk]

/-- Writes `x.toInt` and `y.toInt` with their signs and absolute values. -/
macro "int_signs" x:term:max y:term:max : tactic =>
  `(tactic| (
    have hx0 := Integer.natAbs_pos_of_neg $x
    have hy0 := Integer.natAbs_pos_of_neg $y
    rw [Integer.toInt_sign $x, Integer.toInt_sign $y]
    generalize ($x).toInt.natAbs = NA at *
    generalize ($y).toInt.natAbs = NB at *
    cases hxn : ($x).negative <;> cases hyn : ($y).negative <;> simp_all <;> omega))

@[step] theorem int_add_big_wp (x y : Integer) :
    int_add_big x y ⦃ r => r = Integer.ofInt (x.toInt + y.toInt) ⦄ := by
  unfold int_add_big
  step*
  all_goals
    rw [r_post]; congr 1
    int_signs x y

@[step] theorem int_mul_big_wp (x y : Integer) :
    int_mul_big x y ⦃ r => r = Integer.ofInt (x.toInt * y.toInt) ⦄ := by
  unfold int_mul_big
  step*
  rw [r_post]; congr 1
  rw [Integer.toInt_sign x, Integer.toInt_sign y]
  generalize x.toInt.natAbs = NA at *
  generalize y.toInt.natAbs = NB at *
  cases hxn : x.negative <;> cases hyn : y.negative <;> simp_all

@[step] theorem int_small_spec (a : Integer) :
    int_small a ⦃ o => ∀ x, o = some x → x.val = a.toInt.natAbs ⦄ := by
  obtain ⟨s, m⟩ := a
  unfold int_small
  cases m with
  | Nil => cases s <;> simp [Integer.toInt_mk]
  | Cons d r =>
    simp only
    step*
    all_goals first
      | (simp; done)
      | (intro x hx; simp only [Option.some.injEq] at hx; subst hx
         have hr : r = .Nil := b_post.mp ‹_›; subst hr
         simp_all [Integer.toInt_mk]
         try omega
         done)
      | (simp_all [u32_max_val, U32.max, U32.rMax, U32.numBits, UScalar.lt_equiv]; try omega; done)

@[step] theorem word_bij_spec (w : U64) : word_bij w ⦃ l => l.bij = w.val ⦄ := by
  unfold word_bij
  step*
  · simp_all
  all_goals
    have hw := w.hBounds; simp only [UScalarTy.numBits] at hw
    have hi32 : i.val = 4294967296 := by rw [i_post, Nat.one_shiftLeft, u64_size]
    have hlo : lo.val = (w.val - 1) % 4294967296 := by
      rw [lo_post, UScalar.cast_val_eq, i1_post, hi32, p_post]; simp only [UScalarTy.numBits]; omega
    have hhi : hi.val = (w.val - 1) / 4294967296 := by rw [hi_post, hi32, p_post]
  · have h0 : hi.val = 0 := by rw [‹hi = 0#u64›]; rfl
    subst_vars; simp only [Limbs.bij_cons, Limbs.bij_nil]; omega
  · have h0 : hi.val ≠ 0 := fun h => ‹¬hi = 0#u64› (UScalar.eq_of_val_eq (by simp [h]))
    have h3 : i3.val = hi.val - 1 := by
      rw [i3_post, UScalar.cast_val_eq, i2_post]; simp only [UScalarTy.numBits]; omega
    subst_vars; simp only [Limbs.bij_cons, Limbs.bij_nil]; omega

@[step] theorem int_of_word_spec (neg : Bool) (v : U64) :
    int_of_word neg v ⦃ r => r = Integer.ofInt (if neg then -(v.val : Int) else v.val) ⦄ := by
  unfold int_of_word
  step*
  · rw [Integer.eq_ofInt_iff]; cases neg <;> simp [Integer.toInt_mk]
  · rw [Integer.eq_ofInt_iff, Integer.toInt_mk]
    simp only [ite_true, Int.negSucc_eq]; rw [l_post, i_post]; omega
  · rw [Integer.eq_ofInt_iff, Integer.toInt_mk]; simp [l_post]

@[step] theorem int_add_small_spec (an : Bool) (a : U32) (bn : Bool) (b : U32) :
    int_add_small an a bn b ⦃ r => r = Integer.ofInt
      ((if an then -(a.val : Int) else a.val) + (if bn then -(b.val : Int) else b.val)) ⦄ := by
  unfold int_add_small
  step*
  all_goals
    rw [r_post]; congr 1
    subst_vars
    simp only [U32.cast_U64_val_eq] at *
    split_ifs <;> simp_all [UScalar.lt_equiv] <;> omega

@[step] theorem Integer.add_wp (x y : Integer) :
    Integer.add x y ⦃ r => r = Integer.ofInt (x.toInt + y.toInt) ⦄ := by
  unfold Integer.add
  step*
  rw [r_post]; congr 1
  have ha := o_post a ‹_›; have hb := o1_post b ‹_›
  rw [Integer.toInt_sign x, Integer.toInt_sign y, ← ha, ← hb]

theorem Integer.add_spec (a b : Integer) :
    Integer.add a b = ok (Integer.ofInt (a.toInt + b.toInt)) := eq_ok_of_spec (Integer.add_wp a b)

@[step] theorem Integer.mul_wp (x y : Integer) :
    Integer.mul x y ⦃ r => r = Integer.ofInt (x.toInt * y.toInt) ⦄ := by
  unfold Integer.mul
  step*
  rw [r_post]; congr 1
  have ha := o_post a ‹_›; have hb := o1_post b ‹_›
  subst i_post i1_post
  simp only [U32.cast_U64_val_eq] at i2_post
  rw [i2_post, Integer.toInt_sign x, Integer.toInt_sign y, ← ha, ← hb]
  cases x.negative <;> cases y.negative <;> simp

theorem Integer.mul_spec (a b : Integer) :
    Integer.mul a b = ok (Integer.ofInt (a.toInt * b.toInt)) := eq_ok_of_spec (Integer.mul_wp a b)

@[step] theorem Integer.pow_wp (a : Integer) (n : Std.U32) :
    Integer.pow a n ⦃ r => r = Integer.ofInt (a.toInt ^ n.val) ⦄ := by
  unfold Integer.pow
  cases hxn : a.negative <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> step*
  · rw [r_post]; congr 1
    rw [Integer.toInt_sign a, hxn]
    simp_all
  · rw [r_post]; congr 1
    rw [Integer.toInt_sign a, hxn]
    simp only [l1_post, l_post, ite_true]
    rcases Nat.even_or_odd n.val with he | ho
    · have : n.val % 2 = 0 := Nat.even_iff.mp he
      have hne : x ≠ 1#u32 := fun h => by rw [h] at x_post; simp at x_post; omega
      simp [hne, he.neg_pow]
    · have : n.val % 2 = 1 := Nat.odd_iff.mp ho
      have heq : x = 1#u32 := UScalar.eq_of_val_eq (by simp; omega)
      simp [heq, ho.neg_pow]

theorem Integer.pow_spec (a : Integer) (n : Std.U32) :
    Integer.pow a n = ok (Integer.ofInt (a.toInt ^ n.val)) := eq_ok_of_spec (Integer.pow_wp a n)

theorem bitwise_and_eq (m n : Nat) : Nat.bitwise and m n = m &&& n :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_bitwise rfl, Nat.testBit_and]
theorem bitwise_or_eq (m n : Nat) : Nat.bitwise or m n = m ||| n :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_bitwise rfl, Nat.testBit_or]
theorem bitwise_xor_eq (m n : Nat) : Nat.bitwise bne m n = m ^^^ n :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_bitwise rfl, Nat.testBit_xor]
theorem bitwise_ldiff_eq (m n : Nat) : Nat.bitwise (fun a b => a && !b) m n = Nat.ldiff m n :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_bitwise rfl, Nat.testBit_ldiff]

theorem bitOp_0 : bitOp 0#u8 = and := by funext a b; simp [bitOp]
theorem bitOp_1 : bitOp 1#u8 = or := by funext a b; simp [bitOp]
theorem bitOp_2 : bitOp 2#u8 = bne := by funext a b; cases a <;> cases b <;> simp [bitOp]
theorem bitOp_3 : bitOp 3#u8 = (fun a b => a && !b) := by funext a b; simp [bitOp]

@[step] theorem Integer.bitwise_or_wp (x y : Integer) :
    Integer.bitwise_or x y ⦃ r => r = Integer.ofInt (Int.lor x.toInt y.toInt) ⦄ := by
  unfold Integer.bitwise_or
  obtain ⟨s, m⟩ := x; obtain ⟨t, n⟩ := y
  step*
  all_goals
    rw [r_post]; congr 1; subst_vars
    simp only [Integer.toInt_mk, ite_true, ite_false, Bool.false_eq_true, if_true, if_false, Int.lor,
      l_post, m_post, n_post, bitOp_0, bitOp_1, bitOp_2, bitOp_3] at *
  all_goals simp [bitwise_and_eq, bitwise_or_eq, bitwise_xor_eq, bitwise_ldiff_eq]

@[step] theorem Integer.bitwise_and_wp (x y : Integer) :
    Integer.bitwise_and x y ⦃ r => r = Integer.ofInt (Int.land x.toInt y.toInt) ⦄ := by
  unfold Integer.bitwise_and
  obtain ⟨s, m⟩ := x; obtain ⟨t, n⟩ := y
  step*
  all_goals
    rw [r_post]; congr 1; subst_vars
    simp only [Integer.toInt_mk, ite_true, ite_false, Bool.false_eq_true, if_true, if_false, Int.land,
      l_post, m_post, n_post, bitOp_0, bitOp_1, bitOp_2, bitOp_3] at *
  all_goals simp [bitwise_and_eq, bitwise_or_eq, bitwise_xor_eq, bitwise_ldiff_eq]

@[step] theorem Integer.bitwise_xor_wp (x y : Integer) :
    Integer.bitwise_xor x y ⦃ r => r = Integer.ofInt (Int.xor x.toInt y.toInt) ⦄ := by
  unfold Integer.bitwise_xor
  obtain ⟨s, m⟩ := x; obtain ⟨t, n⟩ := y
  cases s <;> cases t <;> step*
  all_goals
    rw [r_post]; congr 1; subst_vars
    simp only [Integer.toInt_mk, ite_true, ite_false, Bool.false_eq_true, if_true, if_false, Int.xor,
      l_post, m_post, n_post, bitOp_0, bitOp_1, bitOp_2, bitOp_3] at *
  all_goals simp [bitwise_and_eq, bitwise_or_eq, bitwise_xor_eq, bitwise_ldiff_eq]

theorem Integer.bitwise_or_spec (a b : Integer) :
    Integer.bitwise_or a b = ok (Integer.ofInt (Int.lor a.toInt b.toInt)) :=
  eq_ok_of_spec (Integer.bitwise_or_wp a b)

theorem Integer.bitwise_and_spec (a b : Integer) :
    Integer.bitwise_and a b = ok (Integer.ofInt (Int.land a.toInt b.toInt)) :=
  eq_ok_of_spec (Integer.bitwise_and_wp a b)

theorem Integer.bitwise_xor_spec (a b : Integer) :
    Integer.bitwise_xor a b = ok (Integer.ofInt (Int.xor a.toInt b.toInt)) :=
  eq_ok_of_spec (Integer.bitwise_xor_wp a b)

theorem Integer.fits_u32_spec (a : Integer) :
    Integer.fits_u32 a = ok (decide (0 ≤ a.toInt ∧ a.toInt < 2 ^ 32)) := by
  unfold Integer.fits_u32
  obtain ⟨s, m⟩ := a
  cases s
  · simp only [Bool.false_eq_true, ite_false, Integer.toInt_mk]
    cases m with
    | Nil => simp
    | Cons d ds =>
      simp only
      apply eq_ok_of_spec
      step*
      · have := b_post.mp ‹_›; subst this
        have hlt : d < core.num.U32.MAX ↔ d.val < 4294967295 := by
          rw [← u32_max_val]; exact Iff.rfl
        rw [decide_eq_decide, hlt]
        simp only [Limbs.bij_cons, Limbs.bij_nil]; omega
      · cases ds with
        | Nil => simp_all
        | Cons e es => simp only [Limbs.bij_cons]; simp; omega
  · simp [Integer.toInt_mk]

theorem Integer.to_u32_wp (a : Integer) :
    Integer.to_u32 a ⦃ r => (r.val : Int) = if 0 ≤ a.toInt ∧ a.toInt < 2 ^ 32 then a.toInt else 0 ⦄ := by
  unfold Integer.to_u32
  obtain ⟨s, m⟩ := a
  cases s
  · simp only [Bool.false_eq_true, ite_false, Integer.toInt_mk]
    cases m with
    | Nil => simp
    | Cons d ds =>
      simp only
      have hlt : d < core.num.U32.MAX ↔ d.val < 4294967295 := by
        rw [← u32_max_val]; exact Iff.rfl
      step*
      · have := b_post.mp ‹_›; subst this
        have := hlt.mp ‹_›
        split <;> simp only [Limbs.bij_cons, Limbs.bij_nil] at * <;> push_cast at * <;> omega
      · have := b_post.mp ‹_›; subst this
        have : ¬ d.val < 4294967295 := fun h => ‹¬d < core.num.U32.MAX› (hlt.mpr h)
        split <;> simp only [Limbs.bij_cons, Limbs.bij_nil] at * <;> push_cast at * <;> simp <;> omega
      · cases ds with
        | Nil => simp_all
        | Cons e es =>
          split <;> simp only [Limbs.bij_cons] at * <;> push_cast at * <;> simp <;> omega
  · simp [Integer.toInt_mk]

theorem Integer.to_u32_spec (a : Integer) :
    ∃ r : Std.U32, Integer.to_u32 a = ok r ∧
      (r.val : Int) = if 0 ≤ a.toInt ∧ a.toInt < 2 ^ 32 then a.toInt else 0 :=
  spec_returns (Integer.to_u32_wp a)

theorem neg_emod_pow (A P : Nat) (hP : 0 < P) (h : A % P ≠ 0) :
    (-(A : Int)) % (P : Int) = ((P - A % P : Nat) : Int) := by
  have hl : A % P < P := Nat.mod_lt _ hP
  have hA : (A : Int) = (A % P : Nat) + (P : Int) * (A / P : Nat) := by
    exact_mod_cast (Nat.mod_add_div A P).symm
  have : -(A : Int) = ((P - A % P : Nat) : Int) + (P : Int) * (-((A / P : Nat) : Int) - 1) := by
    rw [hA]; push_cast [Nat.cast_sub hl.le]; ring
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

@[step] theorem int_mod_pow2_spec (a : Integer) (k : U64) :
    int_mod_pow2 a k ⦃ r => r = Integer.ofInt (a.toInt % 2 ^ k.val) ⦄ := by
  unfold int_mod_pow2
  have hP : 0 < 2 ^ k.val := Nat.one_le_two_pow
  step*
  · rw [r_post]; congr 1
    have h0 := b_post.mp ‹_›
    rw [int_val_natAbs_neg a ‹_›]
    simp only [Bool.false_eq_true, ite_false]
    rw [h0]
    have : (2:Int) ^ k.val ∣ -(a.toInt.natAbs : Int) := by
      rw [Int.dvd_neg]
      exact_mod_cast Nat.dvd_of_mod_eq_zero (by rw [← l_post]; omega)
    rw [Int.emod_eq_zero_of_dvd this]; simp
  · have : low.val ≠ 0 := fun h => ‹¬b = true› (b_post.mpr h)
    simp; omega
  · have : low.val ≠ 0 := fun h => ‹¬b = true› (b_post.mpr h)
    have : low.val < 2 ^ k.val := by rw [low_post]; exact Nat.mod_lt _ hP
    rw [l2_post, l1_post]; simp only [Limbs.val_nil]; simp; omega
  · rw [r_post]; congr 1
    have hne : low.val ≠ 0 := fun h => ‹¬b = true› (b_post.mpr h)
    rw [int_val_natAbs_neg a ‹_›]
    simp only [Bool.false_eq_true, ite_false]
    have hl : low.val < 2 ^ k.val := by rw [low_post]; exact Nat.mod_lt _ hP
    have := neg_emod_pow a.toInt.natAbs (2 ^ k.val) hP (by rw [← l_post, ← low_post]; exact hne)
    rw [show ((2:Int) ^ k.val) = ((2 ^ k.val : Nat) : Int) by push_cast; rfl, this]
    congr 1
    rw [l3_post, l1_post, l2_post, ← l_post, ← low_post]
    simp only [Limbs.val_nil]
    omega
  · rw [r_post]; congr 1
    rw [int_val_natAbs_pos a (by simpa using ‹¬a.negative = true›)]
    simp only [Bool.false_eq_true, ite_false, low_post, l_post]
    push_cast; rfl

theorem Integer.mod_by_pow2_spec (a : Integer) (n : Std.U32) :
    Integer.mod_by_pow2 a n = ok (Integer.ofInt (Int.emod a.toInt (2 ^ n.val))) := by
  apply eq_ok_of_spec
  unfold Integer.mod_by_pow2
  step*
  rw [r_post, i_post, U32.cast_U64_val_eq]; rfl

theorem ediv_emod_of (a b q r : Int) (hb : b ≠ 0) (h : r + b * q = a) (h0 : 0 ≤ r)
    (h1 : r < b.natAbs) : a / b = q ∧ a % b = r := by
  rcases lt_or_gt_of_ne hb with hn | hp
  · have hc : 0 < -b := by omega
    have := (Int.ediv_emod_unique (a := a) (b := -b) (r := r) (q := -q) hc).mpr
      ⟨by rw [← h]; ring, h0, by omega⟩
    rw [show b = -(-b) by ring, Int.ediv_neg, Int.emod_neg, this.1, this.2]; simp
  · exact (Int.ediv_emod_unique hp).mpr ⟨h, h0, by omega⟩

theorem pair_of (x y qi ri : Int) (i i1 : Integer) (hi : i = Integer.ofInt qi)
    (hi1 : i1 = Integer.ofInt ri) (h : x / y = qi ∧ x % y = ri) :
    i = Integer.ofInt (Int.ediv x y) ∧ i1 = Integer.ofInt (Int.emod x y) := by
  rw [hi, hi1]
  exact ⟨congrArg _ h.1.symm, congrArg _ h.2.symm⟩

theorem Integer.euclidean_qr_wp (x y : Integer) (h : y.toInt ≠ 0) :
    Integer.euclidean_qr x y ⦃ p => p = (Integer.ofInt (Int.ediv x.toInt y.toInt),
          Integer.ofInt (Int.emod x.toInt y.toInt)) ⦄ := by
  unfold Integer.euclidean_qr
  have hb : 0 < y.toInt.natAbs := by omega
  step*
  all_goals
    apply pair_of _ _ _ _ _ _ i_post i1_post
    apply ediv_emod_of _ _ _ _ h
    all_goals
      have hdiv : (x.toInt.natAbs : Int) = (y.toInt.natAbs : Int) * (q.val : Int) + (r.val : Int) := by
        rw [q_post, q_post1, a_post, b_post]; exact_mod_cast (Nat.div_add_mod _ _).symm
      have hrl : r.val < y.toInt.natAbs := by rw [q_post1, b_post]; exact Nat.mod_lt _ hb
      try have hr0 : r.val = 0 := b1_post.mp ‹_›
      try have hrne : r.val ≠ 0 := fun h => ‹¬b1 = true› (b1_post.mpr h)
      try rw [l_post]
      try rw [l1_post, b_post]
      try rw [Integer.toInt_sign x, Integer.toInt_sign y]
      generalize x.toInt.natAbs = A at *
      generalize y.toInt.natAbs = NB at *
      try have hsub : ((NB - r.val - 0 : Nat) : Int) = NB - r.val := by omega
      try rw [hsub]
      cases hxn : x.negative <;> cases hyn : y.negative <;> (try simp only [Limbs.val_nil]) <;> (try simp) <;>
        first
        | omega
        | (simp only [hxn] at *; contradiction)
        | linarith
        | (rw [Nat.cast_sub (by omega)]; linarith)

theorem Integer.euclidean_qr_spec (a b : Integer) (h : b.toInt ≠ 0) :
    Integer.euclidean_qr a b
      = ok (Integer.ofInt (Int.ediv a.toInt b.toInt),
            Integer.ofInt (Int.emod a.toInt b.toInt)) :=
  eq_ok_of_spec (Integer.euclidean_qr_wp a b h)

theorem Integer.bitwise_not_spec (a : Integer) :
    Integer.bitwise_not a = ok (Integer.ofInt (-a.toInt - 1)) := by
  unfold Integer.bitwise_not
  rw [Limbs.clone_eq]
  simp only [bind_ok]
  congr 1
  rw [Integer.eq_ofInt_iff]
  obtain ⟨s, m⟩ := a
  cases s <;> simp [Integer.toInt_mk, Int.negSucc_eq] <;> omega

@[step] theorem Integer.multiply_by_pow2_wp (a : Integer) (n : Std.U32) :
    Integer.multiply_by_pow2 a n ⦃ r => r = Integer.ofInt (a.toInt * 2 ^ n.val) ⦄ := by
  unfold Integer.multiply_by_pow2
  step*
  rw [r_post]; congr 1
  rw [l1_post, l_post, Integer.toInt_sign a]
  cases a.negative <;> simp

theorem Integer.multiply_by_pow2_spec (a : Integer) (n : Std.U32) :
    Integer.multiply_by_pow2 a n = ok (Integer.ofInt (a.toInt * 2 ^ n.val)) :=
  eq_ok_of_spec (Integer.multiply_by_pow2_wp a n)

@[step] theorem Integer.extract_bit_range_wp (a : Integer) (count low : Std.U32) :
    Integer.extract_bit_range a count low ⦃ r =>
      r = Integer.ofInt (a.toInt % 2 ^ (low.val + count.val) / 2 ^ low.val) ⦄ := by
  unfold Integer.extract_bit_range
  step*
  rw [r_post]; congr 1
  have hi2 : i2.val = low.val + count.val := by
    rw [i2_post, i_post, i1_post, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  rw [l1_post, l_post, rem_post, Integer.toInt_ofInt, hi2]
  simp only [Bool.false_eq_true, ite_false]
  have hnn : 0 ≤ a.toInt % 2 ^ (low.val + count.val) := Int.emod_nonneg _ (by positivity)
  rw [Int.natCast_div, Int.natAbs_of_nonneg hnn]
  push_cast; rfl

@[step] theorem Integer.one_extend_wp (a : Integer) (size amount : Std.U32) :
    Integer.one_extend a size amount ⦃ r =>
      r = Integer.ofInt (Int.lor a.toInt ((2 ^ amount.val - 1) * 2 ^ size.val)) ⦄ := by
  unfold Integer.one_extend
  step*
  rw [r_post, i1_post, Integer.toInt_ofInt]
  simp only [Bool.false_eq_true, ite_false, l1_post, l_post, i_post, U32.cast_U64_val_eq]
  have : 1 ≤ 2 ^ amount.val := Nat.one_le_two_pow
  push_cast [Nat.cast_sub this]; rfl

theorem fdiv_fmod_of (a b q r : Int) (hb : b ≠ 0) (h : r + b * q = a)
    (hp : 0 < b → 0 ≤ r ∧ r < b) (hn : b < 0 → b < r ∧ r ≤ 0) :
    Int.fdiv a b = q ∧ Int.fmod a b = r := by
  rcases lt_or_gt_of_ne hb with h' | h'
  · exact (Int.fdiv_fmod_unique' h').mpr ⟨h, hn h'⟩
  · exact (Int.fdiv_fmod_unique h').mpr ⟨h, hp h'⟩

theorem pair_of_f (x y qi ri : Int) (i i1 : Integer) (hi : i = Integer.ofInt qi)
    (hi1 : i1 = Integer.ofInt ri) (h : Int.fdiv x y = qi ∧ Int.fmod x y = ri) :
    i = Integer.ofInt (Int.fdiv x y) ∧ i1 = Integer.ofInt (Int.fmod x y) := by
  rw [hi, hi1]
  exact ⟨congrArg _ h.1.symm, congrArg _ h.2.symm⟩

@[step] theorem int_floor_div_spec (x y : Integer) (h : y.toInt ≠ 0) :
    int_floor_div x y ⦃ p => p = (Integer.ofInt (Int.fdiv x.toInt y.toInt),
          Integer.ofInt (Int.fmod x.toInt y.toInt)) ⦄ := by
  unfold int_floor_div
  have hb : 0 < y.toInt.natAbs := by omega
  step*
  all_goals
    apply pair_of_f _ _ _ _ _ _ i_post i1_post
    apply fdiv_fmod_of _ _ _ _ h
    all_goals
      have hdiv : (x.toInt.natAbs : Int) = (y.toInt.natAbs : Int) * (q.val : Int) + (r.val : Int) := by
        rw [q_post, q_post1, a_post, b_post]; exact_mod_cast (Nat.div_add_mod _ _).symm
      have hrl : r.val < y.toInt.natAbs := by rw [q_post1, b_post]; exact Nat.mod_lt _ hb
      try have hr0 : r.val = 0 := b1_post.mp ‹_›
      try have hrne : r.val ≠ 0 := fun h => ‹¬b1 = true› (b1_post.mpr h)
      try rw [l_post]
      try rw [l1_post, b_post]
      try intro hsgn
      try rw [Integer.toInt_sign x]
      try rw [Integer.toInt_sign y]
      try rw [Integer.toInt_sign y] at hsgn
      generalize x.toInt.natAbs = A at *
      generalize y.toInt.natAbs = NB at *
      cases hxn : x.negative <;> cases hyn : y.negative <;> (try simp only [hxn, hyn] at *) <;>
        (try simp only [Limbs.val_nil] at *) <;> (try simp at *) <;>
        first
        | omega
        | (simp only [hxn, hyn] at *; contradiction)
        | linarith
        | (rw [Nat.cast_sub (by omega)]; linarith)
        | (constructor <;> omega)

theorem Integer.floor_div_quotient_spec (a b : Integer) (h : b.toInt ≠ 0) :
    Integer.floor_div_quotient a b = ok (Integer.ofInt (Int.fdiv a.toInt b.toInt)) := by
  apply eq_ok_of_spec
  unfold Integer.floor_div_quotient
  step*

theorem Integer.floor_div_remainder_spec (a b : Integer) (h : b.toInt ≠ 0) :
    Integer.floor_div_remainder a b = ok (Integer.ofInt (Int.fmod a.toInt b.toInt)) := by
  apply eq_ok_of_spec
  unfold Integer.floor_div_remainder
  step*

end num

end pathos_compiled_checker
