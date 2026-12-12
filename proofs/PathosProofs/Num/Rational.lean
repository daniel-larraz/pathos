module
public import PathosProofs.Num.Integer
public import Mathlib.Data.Rat.Defs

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
    have hD : 0 < d.toInt.natAbs := Int.natAbs_pos.mpr hd
  · rw [g_post, b_post]; exact Nat.gcd_pos_of_pos_right _ hD
  · rw [g_post, b_post]; exact Nat.gcd_pos_of_pos_right _ hD
  · rw [if_neg hd]
    have hp := rat_parts n.negative d.negative n.toInt.natAbs d.toInt.natAbs hD
    simp only at hp
    rw [← Integer.toInt_sign n, ← Integer.toInt_sign d] at hp
    rw [i1_post, i2_post, Rational.ofRat, hp.1, hp.2, qa_post, qb_post, g_post, a_post, b_post]
    simp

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
  rw [r_post]; rfl

theorem Rational.denominator_spec (a : Rational) :
    Rational.denominator a = ok (Integer.ofInt (a.toRat.den : Int)) := by
  apply eq_ok_of_spec
  unfold Rational.denominator
  step*
  rw [r_post]; rfl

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

end num

end pathos_compiled_checker
