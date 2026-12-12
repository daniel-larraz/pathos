module
public import PathosProofs.Num.Defs
public import PathosProofs.Util

/-!
# The arithmetic of `num.rs` on ordinary lists of limbs

What each `nat_*` function of `num.rs` computes, read with `Limbs.val`:
`nat_add` adds, `nat_mul` multiplies, and so on. The functions do not
need their arguments without zero limbs at the end, except `nat_to_bij`
(`Limbs.Trim`), which `nat_trim` provides.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

namespace num

theorem u32_lt (x : U32) : x.val < B := by
  have := x.hBounds; simpa using this

/-- Unfolds the readings of lists and the casts, then `scalar_tac`. -/
macro "limbs_arith" : tactic =>
  `(tactic| (simp only [Limbs.val_cons, Limbs.val_nil, Limbs.bij_cons, Limbs.bij_nil,
      UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, UScalarTy.numBits] at *; scalar_tac))

@[step] theorem cons_spec (d : U32) (r : Limbs) : cons d r ⦃ l => l = .Cons d r ⦄ := by
  simp [cons]

@[step] theorem is_nil_spec (a : Limbs) : is_nil a ⦃ b => (b ↔ a = .Nil) ⦄ := by
  cases a <;> simp [is_nil]

/-- No zero limb at the end. -/
def Limbs.Trim : Limbs → Prop
  | .Nil => True
  | .Cons d r => r.Trim ∧ (r = .Nil → d.val ≠ 0)

theorem Limbs.Trim.eq_nil_iff {a : Limbs} (h : a.Trim) : a = .Nil ↔ a.val = 0 := by
  cases a with
  | Nil => simp
  | Cons d r =>
    simp only [Limbs.Trim] at h
    simp only [reduceCtorEq, false_iff, Limbs.val_cons]
    intro h0
    have hr : r.val = 0 := by omega
    have hr' : r = .Nil := (Limbs.Trim.eq_nil_iff h.1).2 hr
    exact h.2 hr' (by omega)

@[step] theorem nat_is_zero_spec (a : Limbs) : nat_is_zero a ⦃ b => (b ↔ a.val = 0) ⦄ := by
  induction a with
  | Nil => rw [nat_is_zero]; simp
  | Cons d r ih =>
    rw [nat_is_zero]
    split
    · step*; simp_all
    · simp only [WP.spec_ok, Limbs.val_cons, Bool.false_eq_true, false_iff]
      intro h; apply ‹¬d = 0#u32›; apply UScalar.eq_of_val_eq; simp; omega

@[step] theorem nat_trim_spec (a : Limbs) : nat_trim a ⦃ t => t.val = a.val ∧ t.Trim ⦄ := by
  induction a with
  | Nil => rw [nat_trim]; simp [Limbs.Trim]
  | Cons d r ih =>
    rw [nat_trim]
    step* <;> simp_all [Limbs.Trim]

@[step] theorem nat_add_spec (a b : Limbs) (c : U32) :
    nat_add a b c ⦃ r => r.val = a.val + b.val + c.val ⦄ := by
  induction a generalizing b c with
  | Nil =>
    induction b generalizing c with
    | Nil =>
      rw [nat_add]
      split
      · simp_all
      · simp [cons]
    | Cons y ys ih =>
      rw [nat_add]
      simp only [lift]
      step*
      subst r_post
      limbs_arith
  | Cons x xs ih =>
    cases b with
    | Nil =>
      rw [nat_add]
      simp only [lift]
      step*
      subst r_post
      limbs_arith
    | Cons y ys =>
      rw [nat_add]
      simp only [lift]
      step*
      subst r_post
      limbs_arith

@[step] theorem nat_sub_spec (a b : Limbs) (w : U32) (hw : w.val ≤ 1)
    (h : b.val + w.val ≤ a.val) :
    nat_sub a b w ⦃ r => r.val = a.val - b.val - w.val ⦄ := by
  induction a generalizing b w with
  | Nil => rw [nat_sub]; simp
  | Cons x xs ih =>
    cases b with
    | Nil =>
      rw [nat_sub]
      simp only [lift]
      step* <;> (try subst_vars) <;> limbs_arith
    | Cons y ys =>
      rw [nat_sub]
      simp only [lift]
      step* <;> (try subst_vars) <;> limbs_arith

@[step] theorem limb_cmp_spec (x y : U32) : limb_cmp x y ⦃ o => o = compare x.val y.val ⦄ := by
  unfold limb_cmp
  rcases Nat.lt_trichotomy x.val y.val with h | h | h
  · have : x < y := h
    simp [this, compare_lt_iff_lt.mpr h]
  · have : x = y := UScalar.eq_of_val_eq h
    subst this; simp
  · have h1 : ¬ x < y := fun h' => by have : x.val < y.val := h'; omega
    have h2 : x ≠ y := fun h' => by subst h'; omega
    simp [h1, h2, compare_gt_iff_gt.mpr h]

/-- Numbers written with a last digit below `B` compare by their higher
digits first. -/
theorem compare_digits (x y m n : Nat) (hx : x < B) (hy : y < B) :
    compare (x + B * m) (y + B * n) =
      (match compare m n with
       | .lt => .lt
       | .eq => compare x y
       | .gt => .gt) := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by nlinarith)]
  · subst h; rw [compare_eq_iff_eq.mpr rfl]
    rcases Nat.lt_trichotomy x y with h' | h' | h'
    · rw [compare_lt_iff_lt.mpr h', compare_lt_iff_lt.mpr (by omega)]
    · subst h'; simp
    · rw [compare_gt_iff_gt.mpr h', compare_gt_iff_gt.mpr (by omega)]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by nlinarith)]

@[step] theorem nat_cmp_spec (a b : Limbs) : nat_cmp a b ⦃ o => o = compare a.val b.val ⦄ := by
  induction a generalizing b with
  | Nil =>
    rw [nat_cmp]
    step*
    · simp_all
    · rw [compare_lt_iff_lt.mpr (by simp_all; omega)]
  | Cons x xs ih =>
    cases b with
    | Nil =>
      rw [nat_cmp]
      step*
      · simp_all
      · rw [compare_gt_iff_gt.mpr (by simp_all; omega)]
    | Cons y ys =>
      rw [nat_cmp]
      step* <;>
      · simp only [Limbs.val_cons]
        rw [compare_digits _ _ _ _ (u32_lt x) (u32_lt y)]
        cases hc : compare xs.val ys.val <;> simp_all

@[step] theorem nat_lt_spec (a b : Limbs) : nat_lt a b ⦃ r => (r ↔ a.val < b.val) ⦄ := by
  unfold nat_lt
  step* <;> (rw [← compare_lt_iff_lt]; cases hc : compare a.val b.val <;> simp_all)

@[step] theorem nat_mul_limb_spec (a : Limbs) (y c : U32) :
    nat_mul_limb a y c ⦃ r => r.val = a.val * y.val + c.val ⦄ := by
  induction a generalizing c with
  | Nil =>
    rw [nat_mul_limb]
    split
    · simp_all
    · simp [cons]
  | Cons x xs ih =>
    rw [nat_mul_limb]
    simp only [lift]
    have hx := u32_lt x; have hy := u32_lt y; have hc := u32_lt c
    have hxy : x.val * y.val ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
    step*
    subst r_post
    simp only [U32.cast_U64_val_eq] at *
    simp only [Limbs.val_cons, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow,
      UScalarTy.numBits] at *
    rw [show (x.val + B * xs.val) * y.val = x.val * y.val + B * (xs.val * y.val) by ring]
    generalize x.val * y.val = P at *
    generalize xs.val * y.val = Q at *
    omega

@[step] theorem nat_mul_spec (a b : Limbs) : nat_mul a b ⦃ r => r.val = a.val * b.val ⦄ := by
  induction a with
  | Nil => rw [nat_mul]; simp
  | Cons x xs ih =>
    rw [nat_mul]
    step*
    subst_vars
    simp only [Limbs.val_cons] at *
    rw [r_post, l_post, high_post]
    simp
    ring

theorem pow_half (x n : Nat) : x ^ n = x ^ (n / 2) * x ^ (n / 2) * x ^ (n % 2) := by
  rw [← pow_add, ← pow_add]; congr 1; omega

@[step] theorem nat_pow_spec (a : Limbs) (e : U32) : nat_pow a e ⦃ r => r.val = a.val ^ e.val ⦄ := by
  induction hn : e.val using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    have ih' : ∀ e' : U32, e'.val < e.val → nat_pow a e' ⦃ r => r.val = a.val ^ e'.val ⦄ :=
      fun e' h => ih _ (hn ▸ h) e' rfl
    rw [nat_pow]
    step* <;> subst_vars
    · simp_all
    · rw [r_post, l1_post, h2_post, l_post, h_post, i_post, pow_half a.val e.val]
      have : e.val % 2 = 1 := by simp_all
      simp [this]
    · rw [h2_post, l_post, h_post, i_post, pow_half a.val e.val]
      have : e.val % 2 = 0 := by
        have : i1 ≠ 1#u32 := ‹_›
        have : i1.val ≠ 1 := fun h => this (UScalar.eq_of_val_eq (by simp [h]))
        omega
      simp [this]

theorem two_pow_le (k : Nat) (h : 32 ≤ k) : 2 ^ k = B * 2 ^ (k - 32) := by
  rw [show k = 32 + (k - 32) by omega, pow_add]; simp

theorem u32_max_val : (core.num.U32.MAX).val = 4294967295 := by rfl
theorem u32_size : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
theorem u64_size : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]

@[step] theorem nat_ones_spec (k : U64) : nat_ones k ⦃ r => r.val = 2 ^ k.val - 1 ⦄ := by
  induction hn : k.val using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have ih' : ∀ k' : U64, k'.val < k.val → nat_ones k' ⦃ r => r.val = 2 ^ k'.val - 1 ⦄ :=
      fun k' h => ih _ (hn ▸ h) k' rfl
    rw [← hn, nat_ones]
    have hk : k.val < 2 ^ 64 := by scalar_tac
    split
    · simp_all
    · split
      · step*
        subst_vars
        simp only [Limbs.val_cons, u32_max_val, i_post] at *
        rw [l_post, two_pow_le k.val (by scalar_tac)]
        have : 1 ≤ 2 ^ (k.val - 32) := Nat.one_le_two_pow
        generalize 2 ^ (k.val - 32) = P at *
        omega
      · have hk32 : k.val < 32 := by scalar_tac
        have hp : 2 ^ k.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk32
        have hp1 : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
        step* <;> (try subst_vars) <;>
          simp only [UScalar.cast_val_eq, UScalarTy.numBits, Nat.one_shiftLeft, Limbs.val_cons,
            Limbs.val_nil, u32_size] at * <;>
          rw [Nat.mod_eq_of_lt (a := k.val) (by omega)] at * <;>
          rw [Nat.mod_eq_of_lt (a := 2 ^ k.val) (by omega)] at * <;>
          omega

theorem mod_digits (x m P : Nat) (hx : x < B) (hP : 0 < P) :
    (x + B * m) % (B * P) = x + B * (m % P) := by
  have h1 : x + B * m = (x + B * (m % P)) + (B * P) * (m / P) := by
    have := Nat.mod_add_div m P
    nlinarith
  have h2 : x + B * (m % P) < B * P := by
    have : m % P < P := Nat.mod_lt _ hP
    nlinarith
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

@[step] theorem nat_low_bits_spec (a : Limbs) (k : U64) :
    nat_low_bits a k ⦃ r => r.val = a.val % 2 ^ k.val ⦄ := by
  induction a generalizing k with
  | Nil => rw [nat_low_bits]; split <;> simp
  | Cons x xs ih =>
    rw [nat_low_bits]
    split
    · rename_i h; subst h; simp <;> exact Nat.mod_one _
    · have hx := u32_lt x
      split
      · step*
        subst_vars
        simp only [Limbs.val_cons] at *
        rw [l_post, i_post, two_pow_le k.val (by scalar_tac),
          mod_digits _ _ _ hx Nat.one_le_two_pow]
      · have hk32 : k.val < 32 := by scalar_tac
        have hp : 2 ^ k.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk32
        have hp1 : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
        have hkv : (UScalar.cast UScalarTy.U32 k).val = k.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
        step*
        subst_vars
        simp only [Nat.one_shiftLeft, u32_size, hkv, Limbs.val_cons, Limbs.val_nil,
          UScalar.val_and] at *
        rw [i3_post, i2_post, i1_post, Nat.mod_eq_of_lt (by omega), mul_zero, add_zero]
        rw [Nat.and_two_pow_sub_one_eq_mod]
        have hd : B = 2 ^ k.val * 2 ^ (32 - k.val) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : k.val ≤ 32)]; norm_num
        rw [hd, Nat.mul_assoc, Nat.add_mul_mod_self_left]

@[step] theorem nat_divmod_limb_spec (a : Limbs) (y : U32) (hy : y.val ≠ 0) :
    nat_divmod_limb a y ⦃ p => p.1.val = a.val / y.val ∧ p.2.val = a.val % y.val ⦄ := by
  induction a with
  | Nil => rw [nat_divmod_limb]; simp
  | Cons x xs ih =>
    rw [nat_divmod_limb]
    have hx := u32_lt x; have hy' := u32_lt y
    obtain ⟨⟨q, r⟩, hqr, hq, hr⟩ := spec_returns ih
    rw [hqr]
    simp only [lift, bind_tc_ok]
    have hrlt : r.val < y.val := by rw [hr]; exact Nat.mod_lt _ (by omega)
    have hmul : r.val * 2 ^ 32 ≤ (B - 1) * B := Nat.mul_le_mul (by omega) (by omega)
    step*
    subst_vars
    simp only [Nat.one_shiftLeft, u64_size, U32.cast_U64_val_eq, UScalar.cast_val_eq,
      UScalarTy.numBits, Limbs.val_cons] at *
    have hr64 : r.val % 2 ^ 64 = r.val := Nat.mod_eq_of_lt (by omega)
    have hx64 : x.val % 2 ^ 64 = x.val := Nat.mod_eq_of_lt (by omega)
    have hy64 : y.val % 2 ^ 64 = y.val := Nat.mod_eq_of_lt (by omega)
    have h32 : 2 ^ 32 % 2 ^ 64 = 2 ^ 32 := by norm_num
    simp only [hr64, hx64, hy64, h32] at t_post i1_post i2_post i5_post i8_post ⊢
    have ht : t.val = r.val * B + x.val := by rw [t_post, i2_post, i1_post]
    have hxs : xs.val = y.val * q.val + r.val := by
      rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
    have hty : t.val / y.val < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
    have hmy : t.val % y.val < 2 ^ 32 := by
      have := Nat.mod_lt t.val (show 0 < y.val by omega); omega
    rw [i5_post, i8_post, Nat.mod_eq_of_lt hty, Nat.mod_eq_of_lt hmy]
    have key : x.val + B * xs.val = t.val + y.val * (B * q.val) := by rw [ht, hxs]; ring
    rw [key, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left]
    constructor
    · ring
    · rfl

end num

end pathos_compiled_checker
