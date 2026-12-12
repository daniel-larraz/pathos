module
public import PathosProofs.Num.Integer
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor

/-!
# `Rational` in `num.rs`

What the functions of `num.Rational` compute, read with `Rational.toRat`.
A `Rational` is a pair of integers, not always in lowest terms (the
fields are the Rust's): `numerator` and `denominator` bring the pair to
lowest terms on the way out, as `from_integers` does on the way in, so
what they return does not depend on the pair. Two pairs for one number
are different values, and `==` is the derived equality of pairs
(`Rational.eq_iff`).
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

namespace num


theorem rat_parts (sn sd : Bool) (A D : Nat) (hD : 0 < D) :
    let n : Int := if sn then -(A : Int) else A
    let d : Int := if sd then -(D : Int) else D
    ((n : ℚ) / d).num = (if (sn != sd) = true then -((A / Nat.gcd A D : Nat) : Int)
        else ((A / Nat.gcd A D : Nat) : Int)) ∧
    ((n : ℚ) / d).den = D / Nat.gcd A D := by
  intro n d
  have hg : 0 < Nat.gcd A D := Nat.gcd_pos_of_pos_right _ hD
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hqb : 0 < D / Nat.gcd A D := Nat.div_pos (Nat.gcd_le_right _ hD) hg
  have hA : A = Nat.gcd A D * (A / Nat.gcd A D) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A D)).symm
  have hD' : D = Nat.gcd A D * (D / Nat.gcd A D) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A D)).symm
  generalize Nat.gcd A D = g at *
  generalize A / g = a at *
  generalize D / g = b at *
  subst hA hD'
  set N : Int := if (sn != sd) = true then -(a : Int) else a with hN
  have hb : (0 : Int) < (b : Int) := by exact_mod_cast hqb
  have hq : ((n : ℚ) / d) = (N : ℚ) / ((b : Int) : ℚ) := by
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hqb.ne'
    simp only [n, d, hN]
    cases sn <;> cases sd <;> simp <;>
      first
      | rw [mul_div_mul_left _ _ hgq]
      | rw [div_neg, mul_div_mul_left _ _ hgq, neg_div]
      | rw [neg_div, mul_div_mul_left _ _ hgq, neg_div]
  have hc : N.natAbs.Coprime (b : Int).natAbs := by
    simp only [hN]; split <;> simpa using hcop
  rw [hq]
  refine ⟨Rat.num_div_eq_of_coprime hb hc, ?_⟩
  have := Rat.den_div_eq_of_coprime hb hc
  exact_mod_cast this

@[step] theorem Integer.sgn_wp (a : Integer) : Integer.sgn a ⦃ r => r.val = Int.sign a.toInt ⦄ := by
  obtain ⟨r, hr, h⟩ := Integer.sgn_spec a
  rw [hr]; simpa using h

@[step] theorem rat_small_parts_spec (n d : Integer) :
    rat_small_parts n d ⦃ o => ∀ s a b, o = some (s, a, b) →
      ((n.toInt : ℚ) / (d.toInt : ℚ)).num = (if s then -(a.val : Int) else a.val) ∧
      ((((n.toInt : ℚ) / (d.toInt : ℚ)).den : Nat) : Int) = b.val ⦄ := by
  unfold rat_small_parts
  step*
  intro s a b h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hs, ha, hb⟩ := h; subst hs ha hb
  have hx := o_post x ‹_›; have hy := o1_post y ‹_›
  have hy0 : y.val ≠ 0 := fun h => ‹¬y = 0#u32› (UScalar.eq_of_val_eq (by simp [h]))
  have hD : 0 < d.toInt.natAbs := by omega
  have hp := rat_parts n.negative d.negative n.toInt.natAbs d.toInt.natAbs hD
  simp only at hp
  rw [← Integer.toInt_sign n, ← Integer.toInt_sign d] at hp
  rw [hp.1, hp.2, i_post, i1_post, g_post, hx, hy]
  simp

@[step] theorem rat_small_spec (n d : Integer) :
    rat_small n d ⦃ o => ∀ r, o = some r → r = Rational.ofRat ((n.toInt : ℚ) / (d.toInt : ℚ)) ⦄ := by
  unfold rat_small
  step*
  obtain ⟨s, x, y⟩ := t
  have h := o_post s x y ‹_›
  step*
  intro r hr; simp only [Option.some.injEq] at hr; subst hr
  subst i_post i2_post
  rw [i1_post, i3_post, Rational.ofRat, h.1, h.2]
  simp [U32.cast_U64_val_eq]

@[step] theorem rat_big_spec (n d : Integer) (hd : d.toInt ≠ 0) :
    rat_big n d ⦃ r => r = Rational.ofRat ((n.toInt : ℚ) / (d.toInt : ℚ)) ⦄ := by
  unfold rat_big
  have hD : 0 < d.toInt.natAbs := Int.natAbs_pos.mpr hd
  step*
  have hp := rat_parts n.negative d.negative n.toInt.natAbs d.toInt.natAbs hD
  simp only at hp
  rw [← Integer.toInt_sign n, ← Integer.toInt_sign d] at hp
  rw [i_post, i1_post, Rational.ofRat, hp.1, hp.2, qa_post, qb_post, g_post, a_post, b_post]
  simp

@[step] theorem Rational.from_integers_wp (n d : Integer) :
    Rational.from_integers n d ⦃ o => o = if d.toInt = 0 then none
      else some (Rational.ofRat ((n.toInt : ℚ) / (d.toInt : ℚ))) ⦄ := by
  unfold Rational.from_integers
  step*
  · have : d.toInt.sign = 0 := by rw [← i_post, ‹i = 0#i32›]; rfl
    rw [if_pos (Int.sign_eq_zero_iff_zero.mp this)]
  all_goals
    have hd : d.toInt ≠ 0 := by
      intro h0; apply ‹¬i = 0#i32›; apply IScalar.eq_of_val_eq; rw [i_post, h0]; rfl
    rw [if_neg hd]
  · rw [r_post]
  · rename_i v hv; rw [o_post v hv]

theorem Rational.from_integers_spec (n d : Integer) :
    Rational.from_integers n d
      = ok (if d.toInt = 0 then none
            else some (Rational.ofRat ((n.toInt : ℚ) / (d.toInt : ℚ)))) :=
  eq_ok_of_spec (Rational.from_integers_wp n d)

@[step] theorem rat_of_spec (n d : Integer) :
    rat_of n d ⦃ r => r = Rational.ofRat ((n.toInt : ℚ) / (d.toInt : ℚ)) ⦄ := by
  unfold rat_of
  rw [Rational.from_integers_spec]
  by_cases hd : d.toInt = 0
  · rw [if_pos hd]; simp only [bind_ok]; rw [Integer.zero_spec, Integer.one_spec]
    simp [Rational.ofRat, hd]
  · rw [if_neg hd]; simp

theorem Rational.numerator_spec (a : Rational) :
    Rational.numerator a = ok (Integer.ofInt a.toRat.num) := by
  apply eq_ok_of_spec
  unfold Rational.numerator
  step*
  · rw [r_post]; rfl
  · obtain ⟨s, x, y⟩ := t
    have h := o_post s x y ‹_›
    step*
    rw [r_post, Rational.toRat, h.1]; subst i_post; simp [U32.cast_U64_val_eq]

theorem Rational.denominator_spec (a : Rational) :
    Rational.denominator a = ok (Integer.ofInt (a.toRat.den : Int)) := by
  apply eq_ok_of_spec
  unfold Rational.denominator
  step*
  · rw [r_post]; rfl
  · obtain ⟨s, x, y⟩ := t
    have h := o_post s x y ‹_›
    step*
    rw [r_post, Rational.toRat, h.2]; subst i_post; simp [U32.cast_U64_val_eq]

theorem Rational.from_integer_spec (n : Integer) :
    Rational.from_integer n = ok (Rational.ofRat (n.toInt : ℚ)) := by
  unfold Rational.from_integer
  rw [Integer.clone_spec, Integer.one_spec]
  simp [Rational.ofRat, Integer.ofInt_toInt]

theorem Rational.clone_spec (a : Rational) :
    Rational.Insts.CoreCloneClone.clone a = ok a := by
  unfold Rational.Insts.CoreCloneClone.clone
  simp [Integer.clone_spec]

theorem Rational.hash_code_spec (a : Rational) : ∃ h, Rational.hash_code a = ok h := by
  unfold Rational.hash_code
  obtain ⟨h1, e1⟩ := hash_limbs_ok a.numer.mag (if a.numer.negative then 2654435769#u64 else 0#u64)
  split <;> simp_all [lift, hash_limbs_ok]

@[step] theorem Rational.eq_iff (a b : Rational) :
    Rational.Insts.CoreCmpPartialEqRational.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold Rational.Insts.CoreCmpPartialEqRational.eq
  obtain ⟨n, d⟩ := a; obtain ⟨n', d'⟩ := b
  have h1 := Integer.eq_wp n n'
  have h2 := Integer.eq_wp d d'
  step* <;> simp_all

theorem Rational.neg_spec (a : Rational) : Rational.neg a = ok (Rational.ofRat (-a.toRat)) := by
  apply eq_ok_of_spec
  unfold Rational.neg
  step*
  rw [r_post, Rational.toRat, i_post, Integer.toInt_ofInt]; push_cast; rw [neg_div]

theorem Rational.mul_spec (a b : Rational) :
    Rational.mul a b = ok (Rational.ofRat (a.toRat * b.toRat)) := by
  apply eq_ok_of_spec
  unfold Rational.mul
  step*
  rw [r_post, Rational.toRat, Rational.toRat, i_post, i1_post, Integer.toInt_ofInt,
    Integer.toInt_ofInt]; push_cast; rw [div_mul_div_comm]

theorem Rational.div_spec (a b : Rational) :
    Rational.div a b = ok (Rational.ofRat (a.toRat / b.toRat)) := by
  apply eq_ok_of_spec
  unfold Rational.div
  step*
  rw [r_post, Rational.toRat, Rational.toRat, i_post, i1_post, Integer.toInt_ofInt,
    Integer.toInt_ofInt]; push_cast; rw [div_div_div_eq]

theorem Rational.pow_spec (a : Rational) (n : Std.U32) :
    Rational.pow a n = ok (Rational.ofRat (a.toRat ^ n.val)) := by
  apply eq_ok_of_spec
  unfold Rational.pow
  step*
  rw [r_post, Rational.toRat, i_post, i1_post, Integer.toInt_ofInt,
    Integer.toInt_ofInt]; push_cast; rw [div_pow]

theorem Rational.add_spec (x y : Rational) :
    Rational.add x y = ok (Rational.ofRat (x.toRat + y.toRat)) := by
  apply eq_ok_of_spec
  unfold Rational.add
  step*
  rw [r_post]; congr 1
  rw [i2_post, i3_post, i_post, i1_post, Integer.toInt_ofInt, Integer.toInt_ofInt,
    Integer.toInt_ofInt, Integer.toInt_ofInt, a_post, b_post]
  simp only [Rational.ofRat, Integer.toInt_ofInt]
  unfold Rational.toRat
  generalize ((x.numer.toInt : ℚ) / (x.denom.toInt : ℚ)) = q1
  generalize ((y.numer.toInt : ℚ) / (y.denom.toInt : ℚ)) = q2
  have h1 : (q1.den : ℚ) ≠ 0 := by have := q1.den_pos; positivity
  have h2 : (q2.den : ℚ) ≠ 0 := by have := q2.den_pos; positivity
  push_cast
  conv_rhs => rw [← Rat.num_div_den q1, ← Rat.num_div_den q2]
  rw [div_add_div _ _ h1 h2]; ring

theorem Rational.floor_spec (a : Rational) :
    Rational.floor a = ok (Integer.ofInt ⌊a.toRat⌋) := by
  apply eq_ok_of_spec
  unfold Rational.floor
  step*
  · rw [r_post]; simp [Rational.ofRat, Integer.toInt_ofInt]
  · rw [i_post, r_post]
    simp only [Rational.ofRat, Integer.toInt_ofInt]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity), ← Rat.floor_def']; rfl

theorem sign_bounds (z : Int) : -1 ≤ z.sign ∧ z.sign ≤ 1 := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h]; omega

theorem num_div_sign (n d : Int) : ((n : ℚ) / d).num.sign = n.sign * d.sign := by
  rw [← Int.sign_mul]
  rcases lt_trichotomy ((n : ℚ) / d) 0 with h | h | h
  · have h1 := Rat.num_neg.mpr h
    have h2 : n * d < 0 := by
      rcases div_neg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_neg_of_pos_of_neg (by exact_mod_cast a) (by exact_mod_cast b)
      · exact mul_neg_of_neg_of_pos (by exact_mod_cast a) (by exact_mod_cast b)
    rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]
  · rw [h]
    rcases div_eq_zero_iff.mp h with a | a
    · have : n = 0 := by exact_mod_cast a
      simp [this]
    · have : d = 0 := by exact_mod_cast a
      simp [this]
  · have h1 := Rat.num_pos.mpr h
    have h2 : 0 < n * d := by
      rcases div_pos_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_pos (by exact_mod_cast a) (by exact_mod_cast b)
      · exact mul_pos_of_neg_of_neg (by exact_mod_cast a) (by exact_mod_cast b)
    rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]

theorem Rational.sgn_spec (a : Rational) :
    ∃ r : Std.I32, Rational.sgn a = ok r ∧ r.val = Int.sign a.toRat.num := by
  apply spec_returns
  unfold Rational.sgn
  have b1 := sign_bounds a.numer.toInt
  have b2 := sign_bounds a.denom.toInt
  have hp : -1 ≤ a.numer.toInt.sign * a.denom.toInt.sign ∧
      a.numer.toInt.sign * a.denom.toInt.sign ≤ 1 := by constructor <;> nlinarith
  step*
  rw [v_post, i_post, i1_post, Rational.toRat, num_div_sign]

end num

end pathos_compiled_checker
