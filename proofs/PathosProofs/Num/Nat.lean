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

@[step] theorem nat_div_bits_spec (n b : Limbs) (k acc : U32) (hb : 0 < b.val) (hk : k.val ≤ 32)
    (hn : n.val < 2 ^ k.val * b.val) (hacc : acc.val + 2 ^ k.val ≤ B) :
    nat_div_bits n b k acc ⦃ p => p.1.val = acc.val + n.val / b.val ∧ p.2.val = n.val % b.val ⦄ := by
  induction hm : k.val using Nat.strong_induction_on generalizing k n acc with
  | _ m ih =>
    have ih' : ∀ (k' acc' : U32) (n' : Limbs), k'.val < k.val → n'.val < 2 ^ k'.val * b.val →
        acc'.val + 2 ^ k'.val ≤ B →
        nat_div_bits n' b k' acc' ⦃ p => p.1.val = acc'.val + n'.val / b.val ∧ p.2.val = n'.val % b.val ⦄ :=
      fun k' acc' n' h h1 h2 => ih _ (hm ▸ h) n' k' acc' (by omega) h1 h2 rfl
    rw [nat_div_bits]
    step*
    · have : k.val = 0 := by simp_all
      have hnb : n.val < b.val := by simp_all
      simp [Nat.div_eq_of_lt hnb, Nat.mod_eq_of_lt hnb]
    · have hnb : n.val < b.val := by simp_all
      simp [Nat.div_eq_of_lt hnb, Nat.mod_eq_of_lt hnb]
    all_goals (
      have hi32 : i.val < 32 := by omega
      have hp : 2 ^ k.val = 2 * 2 ^ i.val := by
        rw [show k.val = i.val + 1 by omega, pow_succ]; ring
      have hi1 : i1.val = 2 ^ i.val := by
        rw [i1_post, Nat.one_shiftLeft, u32_size]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi32)
      have hpos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow)
    · have h := b2_post.mp ‹_›
      rw [shifted_post, hi1] at h; linarith [Nat.mul_comm b.val (2 ^ i.val)]
    · omega
    · scalar_tac
    · have h : ¬ n.val < shifted.val := fun h => ‹¬b2 = true› (b2_post.mpr h)
      have h2 : 2 ^ k.val * b.val = 2 * (b.val * 2 ^ i.val) := by rw [hp]; ring
      rw [shifted_post, hi1] at h; rw [l_post, shifted_post, hi1, Nat.mul_comm (2 ^ i.val)]
      rw [h2] at hn
      generalize b.val * 2 ^ i.val = X at *
      omega
    · omega
    · have h : ¬ n.val < shifted.val := fun h => ‹¬b2 = true› (b2_post.mpr h)
      rw [shifted_post, hi1] at h
      have hle : b.val * 2 ^ i.val ≤ n.val := by omega
      have hq : 2 ^ i.val ≤ n.val / b.val := (Nat.le_div_iff_mul_le hb).mpr (by linarith [Nat.mul_comm b.val (2 ^ i.val)])
      rw [p_post, p_post1, l_post, shifted_post, hi1, i2_post, hi1, Nat.add_zero, Nat.sub_zero,
        Nat.sub_mul_div, Nat.sub_mul_mod hle]
      omega

@[step] theorem nat_divmod_long_spec (a b : Limbs) (hb : 0 < b.val) :
    nat_divmod_long a b ⦃ p => p.1.val = a.val / b.val ∧ p.2.val = a.val % b.val ⦄ := by
  induction a with
  | Nil => rw [nat_divmod_long]; simp
  | Cons x xs ih =>
    rw [nat_divmod_long]
    have hx := u32_lt x
    have hm : xs.val % b.val < b.val := Nat.mod_lt _ hb
    step*
    · subst_vars
      simp only [Limbs.val_cons, l_post, q_post1] at *
      have : (2:Nat) ^ (32#u32 : U32).val = B := by simp
      rw [this]; nlinarith
    · subst_vars
      simp only [Limbs.val_cons, l_post, q_post, q_post1] at *
      rw [d_post, d_post1, Nat.zero_add]
      have key : x.val + B * xs.val = (x.val + B * (xs.val % b.val)) + b.val * (B * (xs.val / b.val)) := by
        have := Nat.mod_add_div xs.val b.val
        nlinarith
      rw [key, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left]
      exact ⟨rfl, rfl⟩

@[step] theorem nat_limb_spec (a : Limbs) : nat_limb a ⦃ o => ∀ x, o = some x → x.val = a.val ⦄ := by
  cases a with
  | Nil => rw [nat_limb]; simp
  | Cons d r =>
    rw [nat_limb]
    step*
    intro x hx; simp_all

@[step] theorem nat_word_spec (a : Limbs) : nat_word a ⦃ o => ∀ x, o = some x → x.val = a.val ⦄ := by
  cases a with
  | Nil => rw [nat_word]; simp
  | Cons d r =>
    rw [nat_word]
    have hd := u32_lt d
    step
    split
    · simp
    · rename_i _ h
      have hr := o_post h rfl
      have hh' := u32_lt h
      have hmul : h.val * 4294967296 ≤ 18446744069414584320 := by nlinarith
      step*
      all_goals simp only [Nat.one_shiftLeft, u64_size, U32.cast_U64_val_eq, UScalar.cast_val_eq,
        UScalarTy.numBits] at *
      have h32 : (2:Nat) ^ 32 % 18446744073709551616 = 4294967296 := by norm_num
      intro x hx
      simp only [Option.some.injEq] at hx; subst hx
      subst i_post i3_post
      rw [i4_post, i2_post, i1_post, h32]
      simp only [U32.cast_U64_val_eq, Limbs.val_cons, hr]
      ring

theorem u32_ne_of_bne {x : U32} (h : (x != 0#u32) = true) : x.val ≠ 0 := by
  intro h0
  have : x = 0#u32 := by apply UScalar.eq_of_val_eq; rw [h0]; rfl
  simp [this] at h

theorem u32_eq_of_not_bne {x : U32} (h : ¬(x != 0#u32) = true) : x.val = 0 := by
  simpa using h

@[step] theorem word_list_spec (v : U64) : word_list v ⦃ l => l.val = v.val ∧ l.Trim ⦄ := by
  rw [word_list]
  have hv := v.hBounds
  simp only [UScalarTy.numBits] at hv
  step*
  all_goals
    have hi32 : i.val = 4294967296 := by
      rw [i_post, Nat.one_shiftLeft, u64_size]
    have hhi : hi.val = v.val / 4294967296 := by
      rw [hi_post, UScalar.cast_val_eq, i1_post, hi32]; simp only [UScalarTy.numBits]; omega
    have hlo : lo.val = v.val % 4294967296 := by
      rw [lo_post, UScalar.cast_val_eq, i2_post, hi32]; simp only [UScalarTy.numBits]; omega
  · have h1 := u32_ne_of_bne ‹(hi != 0#u32) = true›
    subst_vars
    simp only [Limbs.val_cons, Limbs.val_nil, Limbs.Trim]
    refine ⟨by omega, ⟨⟨trivial, fun _ => h1⟩, fun h => by cases h⟩⟩
  · have h1 := u32_eq_of_not_bne ‹¬(hi != 0#u32) = true›
    have h2 := u32_ne_of_bne ‹(lo != 0#u32) = true›
    subst_vars
    simp only [Limbs.val_cons, Limbs.val_nil, Limbs.Trim]
    refine ⟨by omega, ⟨trivial, fun _ => h2⟩⟩
  · have h1 := u32_eq_of_not_bne ‹¬(hi != 0#u32) = true›
    have h2 := u32_eq_of_not_bne ‹¬(lo != 0#u32) = true›
    simp only [Limbs.val_nil, Limbs.Trim]
    refine ⟨by omega, trivial⟩

@[step] theorem word_gcd_spec (x y : U64) : word_gcd x y ⦃ r => r.val = Nat.gcd x.val y.val ⦄ := by
  induction hm : y.val using Nat.strong_induction_on generalizing x y with
  | _ m ih =>
    rw [word_gcd]
    split
    · simp_all
    · rename_i hy
      have hy' : y.val ≠ 0 := fun h => hy (UScalar.eq_of_val_eq (by simp [h]))
      step
      have hlt : i.val < y.val := by rw [i_post]; exact Nat.mod_lt _ (by omega)
      have := ih i.val (hm ▸ hlt) y i rfl
      apply WP.spec_mono this
      intro r hr
      rw [hr, i_post, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hm]

@[step] theorem limb_gcd_spec (x y : U32) : limb_gcd x y ⦃ r => r.val = Nat.gcd x.val y.val ⦄ := by
  induction hm : y.val using Nat.strong_induction_on generalizing x y with
  | _ m ih =>
    rw [limb_gcd]
    split
    · simp_all
    · rename_i hy
      have hy' : y.val ≠ 0 := fun h => hy (UScalar.eq_of_val_eq (by simp [h]))
      step
      have hlt : i.val < y.val := by rw [i_post]; exact Nat.mod_lt _ (by omega)
      have := ih i.val (hm ▸ hlt) y i rfl
      apply WP.spec_mono this
      intro r hr
      rw [hr, i_post, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hm]

@[step] theorem word_divmod_spec (x y : U64) (hy : y.val ≠ 0) :
    word_divmod x y ⦃ p => p.1.val = x.val / y.val ∧ p.2.val = x.val % y.val ⦄ := by
  rw [word_divmod]
  step*

@[step] theorem small_divmod_spec (a b : Limbs) :
    small_divmod a b ⦃ o => ∀ p, o = some p → p.1.val = a.val / b.val ∧ p.2.val = a.val % b.val ⦄ := by
  rw [small_divmod]
  step*

@[step] theorem nat_divmod_spec (a b : Limbs) (hb : 0 < b.val) :
    nat_divmod a b ⦃ p => p.1.val = a.val / b.val ∧ p.2.val = a.val % b.val ⦄ := by
  rw [nat_divmod]
  step* <;> subst_vars <;> simp_all [Limbs.val_cons, Limbs.val_nil] <;> omega

@[step] theorem small_gcd_spec (a b : Limbs) :
    small_gcd a b ⦃ o => ∀ g, o = some g → g.val = Nat.gcd a.val b.val ∧ g.Trim ⦄ := by
  rw [small_gcd]
  step*

def bitOp (op : U8) : Bool → Bool → Bool := fun a b =>
  if op = 0#u8 then a && b else if op = 1#u8 then a || b
  else if op = 2#u8 then (a ^^ b) else (a && !b)

theorem bitOp_ff (op : U8) : bitOp op false false = false := by
  unfold bitOp; split_ifs <;> rfl

theorem val_testBit (x : U32) (i : Nat) : x.val.testBit i = x.bv.getLsbD i := by
  rw [← UScalar.bv_toNat, BitVec.testBit_toNat]

@[step] theorem limb_bitwise_spec (op : U8) (x y : U32) :
    limb_bitwise op x y ⦃ r => r.val = Nat.bitwise (bitOp op) x.val y.val ⦄ := by
  unfold limb_bitwise
  have h0 : ∀ i, 32 ≤ i → x.bv.getLsbD i = false := fun i h => BitVec.getLsbD_of_ge _ _ h
  split_ifs <;> simp [lift] <;>
    (apply Nat.eq_of_testBit_eq; intro i
     rw [Nat.testBit_bitwise (bitOp_ff op)]
     simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, val_testBit, UScalar.bv_not,
       BitVec.getLsbD_not]
     by_cases hi : i < 32 <;> simp_all [bitOp])

theorem bitwise_digits {f : Bool → Bool → Bool} (hf : f false false = false) (x y m n : Nat)
    (hx : x < B) (hy : y < B) :
    Nat.bitwise f (x + B * m) (y + B * n) = Nat.bitwise f x y + B * Nat.bitwise f m n := by
  have hB : B = 2 ^ 32 := by norm_num
  have hl : Nat.bitwise f x y < 2 ^ 32 := Nat.bitwise_lt_two_pow (by omega) (by omega)
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_bitwise hf, hB, Nat.add_comm x, Nat.add_comm y, Nat.add_comm _ (2 ^ 32 * _),
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ hl]
  split <;> simp [Nat.testBit_bitwise hf]

@[step] theorem nat_bitwise_spec (op : U8) (a b : Limbs) :
    nat_bitwise op a b ⦃ r => r.val = Nat.bitwise (bitOp op) a.val b.val ⦄ := by
  induction a generalizing b with
  | Nil =>
    induction b with
    | Nil => rw [nat_bitwise]; simp
    | Cons y ys ih =>
      rw [nat_bitwise]
      step*
      subst_vars
      have := bitwise_digits (bitOp_ff op) 0 y.val 0 ys.val (by norm_num) (u32_lt y)
      simp only [Limbs.val_cons, Limbs.val_nil, Nat.mul_zero, Nat.add_zero] at *
      rw [this, i_post, l_post]
  | Cons x xs ih =>
    cases b with
    | Nil =>
      rw [nat_bitwise]
      step*
      subst_vars
      have := bitwise_digits (bitOp_ff op) x.val 0 xs.val 0 (u32_lt x) (by norm_num)
      simp only [Limbs.val_cons, Limbs.val_nil, Nat.mul_zero, Nat.add_zero] at *
      rw [this, i_post, l_post]
    | Cons y ys =>
      rw [nat_bitwise]
      step*
      subst_vars
      have := bitwise_digits (bitOp_ff op) x.val y.val xs.val ys.val (u32_lt x) (u32_lt y)
      simp only [Limbs.val_cons] at *
      rw [this, i_post, l_post]

theorem Limbs.clone_eq (a : Limbs) : Limbs.Insts.CoreCloneClone.clone a = ok a := by
  induction a with
  | Nil => rw [Limbs.Insts.CoreCloneClone.clone]
  | Cons x xs ih =>
    rw [Limbs.Insts.CoreCloneClone.clone]
    simp [lift, ih, core.clone.impls.CloneU32.clone]

@[step] theorem Limbs.clone_spec (a : Limbs) :
    Limbs.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  rw [Limbs.clone_eq]; simp

@[step] theorem limbs_eq_spec (a b : Limbs) : limbs_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  induction a generalizing b with
  | Nil => rw [limbs_eq]; step*
  | Cons x xs ih =>
    cases b with
    | Nil => rw [limbs_eq]; simp
    | Cons y ys =>
      rw [limbs_eq]
      split
      · step*; simp_all
      · simp_all

theorem hash_limbs_ok (a : Limbs) (h : U64) : ∃ h', hash_limbs a h = ok h' := by
  induction a generalizing h with
  | Nil => rw [hash_limbs]; simp
  | Cons x xs ih =>
    rw [hash_limbs]
    simp only [lift]
    simp only [bind_ok]
    exact ih _

@[step] theorem bij_to_nat_spec (n : Limbs) (c : U32) (hc : c.val ≤ 1) :
    bij_to_nat n c ⦃ r => r.val = n.bij + c.val ⦄ := by
  induction n generalizing c with
  | Nil =>
    rw [bij_to_nat]
    split
    · simp_all
    · step*; simp_all
  | Cons d ds ih =>
    rw [bij_to_nat]
    have hd := u32_lt d
    step*
    subst_vars
    simp only [Limbs.val_cons, Limbs.bij_cons, UScalar.cast_val_eq, U32.cast_U64_val_eq,
      UScalarTy.numBits, Nat.shiftRight_eq_div_pow] at *
    omega

@[step] theorem nat_to_bij_spec (a : Limbs) (w : U32) (hw : w.val ≤ 1) (ht : a.Trim)
    (h : w.val ≤ a.val) : nat_to_bij a w ⦃ r => r.bij = a.val - w.val ⦄ := by
  induction a generalizing w with
  | Nil => rw [nat_to_bij]; simp
  | Cons d ds ih =>
    rw [nat_to_bij]
    have hd := u32_lt d
    simp only [Limbs.Trim] at ht
    have hds : ds ≠ .Nil → 1 ≤ ds.val := fun hn => by
      have := (Limbs.Trim.eq_nil_iff ht.1).not.mp hn; omega
    step*
    all_goals subst_vars
    all_goals simp only [Limbs.bij_cons, Limbs.val_cons, Limbs.bij_nil, Limbs.val_nil,
      UScalar.cast_val_eq, U32.cast_U64_val_eq, UScalarTy.numBits, Nat.one_shiftLeft, u64_size] at *
    · have := b_post.mp trivial; subst this; simp
    · omega
    · omega
    · have h1 := hds (fun h => ‹¬b = true› (b_post.mpr h))
      have hdw : d.val ≤ w.val := by scalar_tac
      have hd64 : d.val % 2 ^ 64 = d.val := Nat.mod_eq_of_lt (by omega)
      have hw64 : w.val % 2 ^ 64 = w.val := Nat.mod_eq_of_lt (by omega)
      rw [hd64] at i2_post; rw [hw64] at i4_post
      norm_num at i1_post
      omega

theorem compare_bij_digits (x y m n : Nat) (hx : x < B) (hy : y < B) :
    compare (x + 1 + B * m) (y + 1 + B * n) =
      (match compare m n with
       | .lt => .lt
       | .eq => compare x y
       | .gt => .gt) := by
  have hs : ∀ a b : Nat, compare (a + 1) (b + 1) = compare a b := by
    intro a b
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]
    · rw [h, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
    · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]
  rw [Nat.add_right_comm x, Nat.add_right_comm y, hs]
  exact compare_digits x y m n hx hy

@[step] theorem bij_cmp_spec (a b : Limbs) : bij_cmp a b ⦃ o => o = compare a.bij b.bij ⦄ := by
  induction a generalizing b with
  | Nil =>
    rw [bij_cmp]
    step* <;> cases b <;> first | (simp_all; done) | rw [compare_lt_iff_lt.mpr (by simp)]
  | Cons x xs ih =>
    cases b with
    | Nil =>
      rw [bij_cmp]
      simp only [WP.spec_ok]
      rw [compare_gt_iff_gt.mpr (by simp)]
    | Cons y ys =>
      rw [bij_cmp]
      step* <;>
      · simp only [Limbs.bij_cons]
        rw [compare_bij_digits _ _ _ _ (u32_lt x) (u32_lt y)]
        cases hc : compare xs.bij ys.bij <;> simp_all

@[step] theorem nat_shift_limbs_spec (n : U32) (a : Limbs) :
    nat_shift_limbs n a ⦃ r => r.val = B ^ n.val * a.val ⦄ := by
  induction hn : n.val using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    have ih' : ∀ n' : U32, n'.val < n.val → nat_shift_limbs n' a ⦃ r => r.val = B ^ n'.val * a.val ⦄ :=
      fun n' h => ih _ (hn ▸ h) n' rfl
    rw [nat_shift_limbs]
    step*
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [r_post]; simp only [Limbs.val_cons, l_post, i_post, hn]
    simp [pow_succ]; ring

@[step] theorem nat_drop_limbs_spec (n : U32) (a : Limbs) :
    nat_drop_limbs n a ⦃ r => r.val = a.val / B ^ n.val ⦄ := by
  induction a generalizing n with
  | Nil => rw [nat_drop_limbs]; split <;> simp [Limbs.clone_eq]
  | Cons x xs ih =>
    rw [nat_drop_limbs]
    split
    · simp_all [Limbs.clone_eq]
    · step*
      simp only [Limbs.val_cons]
      rw [r_post, i_post]
      have : n.val = (n.val - 1) + 1 := by omega
      rw [this, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1
      have hx := u32_lt x
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx]; simp

theorem pow_split (k : Nat) : 2 ^ k = B ^ (k / 32) * 2 ^ (k % 32) := by
  rw [show B = 2 ^ 32 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega

@[step] theorem nat_shl_spec (a : Limbs) (k : U32) :
    nat_shl a k ⦃ r => r.val = a.val * 2 ^ k.val ⦄ := by
  unfold nat_shl
  have h32 : 2 ^ (k.val % 32) < 4294967296 := lt_of_lt_of_eq (Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))) (by norm_num)
  step*
  rw [r_post, l_post, i_post, i2_post, Nat.one_shiftLeft, u32_size, i1_post, Nat.mod_eq_of_lt h32,
    pow_split k.val]
  ring

@[step] theorem nat_shr_spec (a : Limbs) (k : U32) :
    nat_shr a k ⦃ r => r.val = a.val / 2 ^ k.val ⦄ := by
  unfold nat_shr
  have h32 : 2 ^ (k.val % 32) < 4294967296 := lt_of_lt_of_eq (Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))) (by norm_num)
  step*
  · rw [i2_post, Nat.one_shiftLeft, u32_size, i1_post, Nat.mod_eq_of_lt h32]; positivity
  · rw [q_post, l_post, i2_post, Nat.one_shiftLeft, u32_size, i1_post, i_post, Nat.mod_eq_of_lt h32,
      Nat.div_div_eq_div_mul, ← pow_split]

/-! ### The binary gcd -/

theorem u32_eq_iff_val {x y : U32} : x = y ↔ x.val = y.val :=
  ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem two_pow_dvd_B {k : Nat} (hk : k ≤ 32) : 2 ^ k ∣ B := by
  rw [show (4294967296 : Nat) = 2 ^ 32 by norm_num]; exact Nat.pow_dvd_pow 2 hk

/-- Below `2^32`, divisibility by a power of two is the low limb's. -/
theorem two_pow_dvd_cons_iff {k : Nat} (hk : k ≤ 32) (x : U32) (r : Limbs) :
    2 ^ k ∣ (Limbs.Cons x r).val ↔ 2 ^ k ∣ x.val := by
  rw [Limbs.val_cons]
  exact Nat.dvd_add_left (Dvd.dvd.mul_right (two_pow_dvd_B hk) _)

/-- `n / 2^k` is odd when `2^k` divides `n` and `2^(k+1)` does not. -/
theorem div_two_pow_odd {n k : Nat} (h1 : 2 ^ k ∣ n) (h2 : ¬ 2 ^ (k + 1) ∣ n) :
    n / 2 ^ k % 2 = 1 := by
  obtain ⟨m, rfl⟩ := h1
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  by_contra h
  apply h2
  obtain ⟨c, rfl⟩ : 2 ∣ m := by omega
  exact ⟨c, by rw [pow_succ]; ring⟩

theorem lt_32_of_two_pow_dvd {x : U32} {k : Nat} (hx : x.val ≠ 0) (h : 2 ^ k ∣ x.val) :
    k < 32 := by
  have hle : 2 ^ k ≤ x.val := Nat.le_of_dvd (by omega) h
  have hlt := u32_lt x
  by_contra hk
  have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

@[step] theorem limb_twos_spec (x : U32) (hx : x.val ≠ 0) :
    limb_twos x ⦃ r => r.val < 32 ∧ 2 ^ r.val ∣ x.val ∧ ¬ 2 ^ (r.val + 1) ∣ x.val ⦄ := by
  induction hm : x.val using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    have ih' : ∀ (x' : U32), x'.val < x.val → x'.val ≠ 0 →
        limb_twos x' ⦃ r => r.val < 32 ∧ 2 ^ r.val ∣ x'.val ∧ ¬ 2 ^ (r.val + 1) ∣ x'.val ⦄ :=
      fun x' h h0 => ih _ (hm ▸ h) x' h0 rfl
    rw [limb_twos]
    have hx0 : ¬ x = 0#u32 := fun h => hx (by simp [h])
    simp only [hx0, ite_false]
    step*
    · have h1 : i.val = 1 := by simp_all
      norm_num
      omega
    · subst hm
      have hne : i.val ≠ 1 := fun h => ‹¬i = 1#u32› (UScalar.eq_of_val_eq (by simp [h]))
      have hx2 : x.val = i1.val * 2 := by omega
      have hd : 2 ^ r.val ∣ x.val := by
        rw [r_post, hx2, pow_succ]; exact Nat.mul_dvd_mul_right i2_post1 2
      refine ⟨lt_32_of_two_pow_dvd hx hd, hd, ?_⟩
      rw [r_post, hx2, pow_succ]
      intro h; exact i2_post2 (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h)
  
@[step] theorem limb_common_twos_spec (x y : U32) (hxy : x.val ≠ 0 ∨ y.val ≠ 0) :
    limb_common_twos x y ⦃ s => s.val < 32 ∧ 2 ^ s.val ∣ x.val ∧ 2 ^ s.val ∣ y.val ∧
      (¬ 2 ^ (s.val + 1) ∣ x.val ∨ ¬ 2 ^ (s.val + 1) ∣ y.val) ⦄ := by
  rw [limb_common_twos]
  split
  · have hx : x.val = 0 := by simp_all
    have hy : y.val ≠ 0 := by omega
    step*
    rw [hx]
    exact ⟨‹_›, dvd_zero _, ‹_›, Or.inr ‹_›⟩
  · have hx : x.val ≠ 0 := fun h => ‹¬x = 0#u32› (UScalar.eq_of_val_eq (by simp [h]))
    split
    · have hy : y.val = 0 := by simp_all
      step*
      rw [hy]
      exact ⟨‹_›, ‹_›, dvd_zero _, Or.inl ‹_›⟩
    · have hy : y.val ≠ 0 := fun h => ‹¬y = 0#u32› (UScalar.eq_of_val_eq (by simp [h]))
      step*
      · exact ⟨p_post, p_post1, Nat.pow_dvd_of_le_of_pow_dvd (by scalar_tac) q_post1, Or.inl p_post2⟩
      · exact ⟨q_post, Nat.pow_dvd_of_le_of_pow_dvd (by scalar_tac) p_post1, q_post1, Or.inr q_post2⟩

@[step] theorem nat_is_odd_spec (a : Limbs) : nat_is_odd a ⦃ b => (b ↔ a.val % 2 = 1) ⦄ := by
  unfold nat_is_odd
  split <;> step*
  · simp
  · rw [decide_eq_true_eq, u32_eq_iff_val, Limbs.val_cons]
    have : (1#u32).val = 1 := rfl
    omega

@[step] theorem nat_odd_part_spec (a : Limbs) (ha : a.val ≠ 0) :
    nat_odd_part a ⦃ o => o.val % 2 = 1 ∧ ∃ j, a.val = o.val * 2 ^ j ⦄ := by
  induction a with
  | Nil => simp at ha
  | Cons x xs ih =>
    rw [nat_odd_part]
    split
    · have hx : x.val = 0 := by simp_all
      have hxs : xs.val ≠ 0 := by simp only [Limbs.val_cons] at ha; omega
      apply WP.spec_mono (ih hxs)
      rintro o ⟨hodd, j, hj⟩
      refine ⟨hodd, j + 32, ?_⟩
      rw [Limbs.val_cons, hx, hj, pow_add]; ring
    · have hx : x.val ≠ 0 := fun h => ‹¬x = 0#u32› (UScalar.eq_of_val_eq (by simp [h]))
      step
      apply WP.spec_mono (nat_shr_spec _ _)
      intro r r_post
      have hd : 2 ^ i.val ∣ (Limbs.Cons x xs).val :=
        (two_pow_dvd_cons_iff (by omega) x xs).2 i_post1
      have hnd : ¬ 2 ^ (i.val + 1) ∣ (Limbs.Cons x xs).val := by
        rw [two_pow_dvd_cons_iff (by omega)]; exact i_post2
      rw [r_post]
      exact ⟨div_two_pow_odd hd hnd, i.val, (Nat.div_mul_cancel hd).symm⟩

@[step] theorem nat_odd_gcd_loop_spec (a b : Limbs) (hb : b.val % 2 = 1) :
    nat_odd_gcd_loop a b ⦃ r => r.val = Nat.gcd a.val b.val ∧ r.Trim ⦄ := by
  induction hm : a.val + b.val using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
    have ih' : ∀ (a' b' : Limbs), a'.val + b'.val < a.val + b.val → b'.val % 2 = 1 →
        nat_odd_gcd_loop a' b' ⦃ r => r.val = Nat.gcd a'.val b'.val ∧ r.Trim ⦄ :=
      fun a' b' h hb' => ih _ (hm ▸ h) a' b' hb' rfl
    rw [nat_odd_gcd_loop]
    step
    split
    · have ha : a.val = 0 := by simp_all
      apply WP.spec_mono (nat_trim_spec b)
      rintro t ⟨ht, htr⟩
      rw [ha, Nat.gcd_zero_left]; exact ⟨ht, htr⟩
    · have ha : a.val ≠ 0 := by simp_all
      step
      have hodd := o_post
      have hj := o_post1
      have hcop : Nat.Coprime (2 ^ j) b.val :=
        Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hb))
      have hg : Nat.gcd a.val b.val = Nat.gcd o.val b.val := by
        rw [hj]; exact Nat.Coprime.gcd_mul_right_cancel o.val hcop
      have hoa : o.val ≤ a.val := by rw [hj]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
      step
      split
      · have hlt : o.val < b.val := compare_lt_iff_lt.1 o1_post.symm
        step
        apply WP.spec_mono (ih' a1 o (by omega) hodd)
        rintro r ⟨hr, htr⟩
        refine ⟨?_, htr⟩
        rw [hr, a1_post, hg, Nat.sub_zero, Nat.gcd_sub_self_left (by omega), Nat.gcd_comm]
      · have heq : o.val = b.val := compare_eq_iff_eq.1 o1_post.symm
        apply WP.spec_mono (nat_trim_spec b)
        rintro t ⟨ht, htr⟩
        rw [hg, heq, Nat.gcd_self]; exact ⟨ht, htr⟩
      · have hgt : b.val < o.val := compare_gt_iff_gt.1 o1_post.symm
        step
        apply WP.spec_mono (ih' a1 b (by omega) hb)
        rintro r ⟨hr, htr⟩
        refine ⟨?_, htr⟩
        rw [hr, a1_post, hg, Nat.sub_zero, Nat.gcd_sub_self_left (by omega)]

@[step] theorem nat_odd_gcd_spec (a b : Limbs) (hb : b.val % 2 = 1) :
    nat_odd_gcd a b ⦃ r => r.val = Nat.gcd a.val b.val ∧ r.Trim ⦄ :=
  nat_odd_gcd_loop_spec a b hb

@[step] theorem nat_gcd_twos_spec (a b : Limbs) (s : U32)
    (ha : 2 ^ s.val ∣ a.val) (hb : 2 ^ s.val ∣ b.val)
    (hodd : ¬ 2 ^ (s.val + 1) ∣ a.val ∨ ¬ 2 ^ (s.val + 1) ∣ b.val) :
    nat_gcd_twos a b s ⦃ r => r.val = Nat.gcd a.val b.val ∧ r.Trim ⦄ := by
  rw [nat_gcd_twos]
  step
  step
  step
  have hA : a.val = a2.val * 2 ^ s.val := by rw [a2_post]; exact (Nat.div_mul_cancel ha).symm
  have hB : b.val = b2.val * 2 ^ s.val := by rw [b2_post]; exact (Nat.div_mul_cancel hb).symm
  have hgab : Nat.gcd a.val b.val = Nat.gcd a2.val b2.val * 2 ^ s.val := by
    rw [hA, hB, Nat.gcd_mul_right]
  split
  · have hb2 : b2.val % 2 = 1 := b1_post.1 (by assumption)
    step
    step
    apply WP.spec_mono (nat_trim_spec _)
    rintro t ⟨ht, htr⟩
    exact ⟨by rw [ht, l_post, g_post, hgab], htr⟩
  · have ha2 : a2.val % 2 = 1 := by
      rcases hodd with h | h
      · rw [a2_post]; exact div_two_pow_odd ha h
      · exfalso; apply ‹¬b1 = true›; rw [b1_post, b2_post]; exact div_two_pow_odd hb h
    step
    step
    apply WP.spec_mono (nat_trim_spec _)
    rintro t ⟨ht, htr⟩
    exact ⟨by rw [ht, l_post, g_post, hgab, Nat.gcd_comm], htr⟩

@[step] theorem nat_binary_gcd_spec (a b : Limbs) :
    nat_binary_gcd a b ⦃ r => r.val = Nat.gcd a.val b.val ∧ r.Trim ⦄ := by
  induction a generalizing b with
  | Nil =>
    unfold nat_binary_gcd
    step
    split
    · apply WP.spec_mono (nat_trim_spec b)
      rintro t ⟨ht, htr⟩
      rw [Limbs.val_nil, Nat.gcd_zero_left]; exact ⟨ht, htr⟩
    · simp_all
  | Cons x xs ih =>
    unfold nat_binary_gcd
    step
    split
    · have ha : (Limbs.Cons x xs).val = 0 := by simp_all
      apply WP.spec_mono (nat_trim_spec b)
      rintro t ⟨ht, htr⟩
      rw [ha, Nat.gcd_zero_left]; exact ⟨ht, htr⟩
    · have ha : (Limbs.Cons x xs).val ≠ 0 := by simp_all
      step
      split
      · have hb : b.val = 0 := by simp_all
        apply WP.spec_mono (nat_trim_spec _)
        rintro t ⟨ht, htr⟩
        rw [hb, Nat.gcd_zero_right]; exact ⟨ht, htr⟩
      · have hb : b.val ≠ 0 := by simp_all
        cases b with
        | Nil => simp at hb
        | Cons y ys =>
          simp only []
          have twos : ∀ (sv : U32), sv.val < 32 → 2 ^ sv.val ∣ x.val → 2 ^ sv.val ∣ y.val →
              (¬ 2 ^ (sv.val + 1) ∣ x.val ∨ ¬ 2 ^ (sv.val + 1) ∣ y.val) →
              nat_gcd_twos (Limbs.Cons x xs) (Limbs.Cons y ys) sv ⦃ r =>
                r.val = Nat.gcd (Limbs.Cons x xs).val (Limbs.Cons y ys).val ∧ r.Trim ⦄ := by
            intro sv h32 hx hy hodd
            apply nat_gcd_twos_spec _ _ sv
            · exact (two_pow_dvd_cons_iff (by omega) x xs).2 hx
            · exact (two_pow_dvd_cons_iff (by omega) y ys).2 hy
            · rw [two_pow_dvd_cons_iff (by omega), two_pow_dvd_cons_iff (by omega)]; exact hodd
          split
          · have hx : x.val = 0 := by simp_all
            split
            · have hy : y.val = 0 := by simp_all
              have hxs : xs.val ≠ 0 := by simp only [Limbs.val_cons] at ha; omega
              step with ih ys as ⟨l, hl, hlt⟩
              apply WP.spec_mono (cons_spec _ _)
              intro c l_post
              refine ⟨?_, ?_⟩
              · rw [l_post, Limbs.val_cons, Limbs.val_cons, Limbs.val_cons, hl, hx, hy]
                simp only [Nat.zero_add, show (0#u32).val = 0 from rfl]
                rw [Nat.gcd_mul_left]
              · rw [l_post, Limbs.Trim]
                refine ⟨hlt, fun h => ?_⟩
                have : l.val = 0 := (Limbs.Trim.eq_nil_iff hlt).1 h
                rw [hl] at this
                exact absurd (Nat.eq_zero_of_gcd_eq_zero_left this) hxs
            · have hy : y.val ≠ 0 := fun h => ‹¬y = 0#u32› (UScalar.eq_of_val_eq (by simp [h]))
              step
              exact twos i i_post i_post1 i_post2 i_post3
          · have hx : x.val ≠ 0 := fun h => ‹¬x = 0#u32› (UScalar.eq_of_val_eq (by simp [h]))
            step
            exact twos i i_post i_post1 i_post2 i_post3

@[step] theorem nat_gcd_spec (a b : Limbs) :
    nat_gcd a b ⦃ r => r.val = Nat.gcd a.val b.val ∧ r.Trim ⦄ := by
  rw [nat_gcd]
  step*

end num

end pathos_compiled_checker
