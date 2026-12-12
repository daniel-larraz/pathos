module
public import MiniChecker.Runtime
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# What a value of `num.rs`'s types stands for

`num.rs` keeps a natural number as a list of 32-bit limbs (`num.Limbs`,
least significant first), read in one of two ways:

* `Limbs.val`, ordinary base `2^32`: `d :: ds` is `d + 2^32 * ds`. The
  arithmetic of `num.rs` (`nat_*`) works on these; zero limbs at the end
  are allowed.
* `Limbs.bij`, bijective base `2^32`: `d :: ds` is `(d + 1) + 2^32 * ds`.
  Every natural number has exactly one such list (`Limbs.ofBij`).

An `Integer` is a sign and a bijective list, and stands for `Int.ofNat` or
`Int.negSucc` of it, so `Integer.ofInt` and `Integer.toInt` are inverse
bijections: equal numbers are equal values. A `Rational` stands for its
numerator divided by its denominator (zero when that is zero).
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

namespace num

/-- `2^32`, the base of the limbs. -/
scoped notation "B" => (4294967296 : Nat)

/-- The ordinary reading of a list of limbs. -/
def Limbs.val : Limbs → Nat
  | .Nil => 0
  | .Cons d r => d.val + B * r.val

/-- The bijective reading of a list of limbs. -/
def Limbs.bij : Limbs → Nat
  | .Nil => 0
  | .Cons d r => d.val + 1 + B * r.bij

@[simp] theorem Limbs.val_nil : Limbs.Nil.val = 0 := rfl
@[simp] theorem Limbs.val_cons (d : U32) (r : Limbs) : (Limbs.Cons d r).val = d.val + B * r.val := rfl
@[simp] theorem Limbs.bij_nil : Limbs.Nil.bij = 0 := rfl
@[simp] theorem Limbs.bij_cons (d : U32) (r : Limbs) :
    (Limbs.Cons d r).bij = d.val + 1 + B * r.bij := rfl

/-- A limb with the value `n mod 2^32`. -/
def limbOf (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩

@[simp] theorem limbOf_val (n : Nat) : (limbOf n).val = n % B := by
  show (BitVec.ofNat 32 n).toNat = n % B
  rw [BitVec.toNat_ofNat]

theorem limbOf_of_val (d : U32) : limbOf d.val = d := by
  apply UScalar.eq_of_val_eq
  rw [limbOf_val]
  have := d.hBounds
  simp only [UScalarTy.numBits] at this
  omega

/-- The bijective list of a natural number. -/
def Limbs.ofBij (n : Nat) : Limbs :=
  if n = 0 then .Nil else .Cons (limbOf ((n - 1) % B)) (Limbs.ofBij ((n - 1) / B))
termination_by n
decreasing_by omega

theorem Limbs.ofBij_zero : Limbs.ofBij 0 = .Nil := by
  rw [Limbs.ofBij]; simp

theorem Limbs.ofBij_pos (n : Nat) (h : n ≠ 0) :
    Limbs.ofBij n = .Cons (limbOf ((n - 1) % B)) (Limbs.ofBij ((n - 1) / B)) := by
  rw [Limbs.ofBij]; simp [h]

theorem Limbs.bij_ofBij (n : Nat) : (Limbs.ofBij n).bij = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; rw [Limbs.ofBij_zero]; rfl
    · rw [Limbs.ofBij_pos n h, Limbs.bij_cons, ih _ (by omega), limbOf_val]
      omega

theorem Limbs.ofBij_bij (l : Limbs) : Limbs.ofBij l.bij = l := by
  induction l with
  | Nil => exact Limbs.ofBij_zero
  | Cons d r ih =>
    have hd := d.hBounds
    simp only [UScalarTy.numBits] at hd
    rw [Limbs.ofBij_pos _ (by simp), Limbs.bij_cons]
    have h1 : (d.val + 1 + B * r.bij - 1) % B = d.val := by omega
    have h2 : (d.val + 1 + B * r.bij - 1) / B = r.bij := by omega
    rw [h1, h2, ih, limbOf_of_val]

theorem Limbs.bij_inj {a b : Limbs} (h : a.bij = b.bij) : a = b := by
  rw [← Limbs.ofBij_bij a, ← Limbs.ofBij_bij b, h]

/-- The integer a value of the Rust type stands for. -/
def Integer.toInt (a : Integer) : Int :=
  if a.negative then Int.negSucc a.mag.bij else (a.mag.bij : Int)

/-- The value of the Rust type for an integer. -/
def Integer.ofInt : Int → Integer
  | .ofNat n => ⟨false, Limbs.ofBij n⟩
  | .negSucc n => ⟨true, Limbs.ofBij n⟩

theorem Integer.toInt_ofInt (z : Int) : (Integer.ofInt z).toInt = z := by
  cases z with
  | ofNat n => simp [Integer.ofInt, Integer.toInt, Limbs.bij_ofBij]
  | negSucc n => simp [Integer.ofInt, Integer.toInt, Limbs.bij_ofBij]

theorem Integer.ofInt_toInt (a : Integer) : Integer.ofInt a.toInt = a := by
  obtain ⟨s, m⟩ := a
  cases s <;> simp [Integer.toInt, Integer.ofInt, Limbs.ofBij_bij]

theorem Integer.toInt_inj {a b : Integer} : a.toInt = b.toInt ↔ a = b := by
  constructor
  · intro h; rw [← Integer.ofInt_toInt a, ← Integer.ofInt_toInt b, h]
  · intro h; rw [h]

/-- The rational a value of the Rust type stands for. -/
def Rational.toRat (a : Rational) : ℚ := (a.numer.toInt : ℚ) / (a.denom.toInt : ℚ)

/-- The value of the Rust type for a rational: its numerator and
denominator in lowest terms. -/
def Rational.ofRat (q : ℚ) : Rational := ⟨Integer.ofInt q.num, Integer.ofInt q.den⟩

theorem Rational.toRat_ofRat (q : ℚ) : (Rational.ofRat q).toRat = q := by
  simp only [Rational.toRat, Rational.ofRat, Integer.toInt_ofInt]
  push_cast
  exact Rat.num_div_den q

end num

end pathos_compiled_checker
