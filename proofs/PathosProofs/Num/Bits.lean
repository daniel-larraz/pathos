module
public import PathosProofs.Num.Rational

/-!
# The binary digits of numbers

`Integer.bits`, `Rational.bits` and `Lit.bits` measure the numbers the
store holds, which `Limits::bits` bounds. Nothing here says what they
compute, only that they answer: the store refuses a number past the limit
with an error, so what a proof of the checker needs is that measuring a
number never fails.

Written by hand.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

namespace num

theorem u64_max_val : (core.num.U64.MAX).val = 18446744073709551615 := by rfl

@[step] theorem limb_bits_spec (d : U32) : limb_bits d ⦃ b => b.val ≤ d.val ⦄ := by
  induction h : d.val using Nat.strong_induction_on generalizing d with
  | _ n ih =>
  rw [limb_bits]
  split
  · simp
  · step as ⟨q, hq⟩
    have hlt : q.val < n := by scalar_tac
    step with ih q.val hlt q rfl as ⟨b, hb⟩
    step*

theorem limb_bits_ok (d : U32) : ∃ b, limb_bits d = ok b := by
  obtain ⟨b, hb, _⟩ := spec_returns (limb_bits_spec d); exact ⟨b, hb⟩

theorem nat_bits_ok (a : Limbs) : ∃ b, nat_bits a = ok b := by
  induction a with
  | Nil => rw [nat_bits]; simp
  | Cons d rest ih =>
    rw [nat_bits]
    obtain ⟨r, hr⟩ := ih
    simp only [hr, bind_ok]
    split
    · exact limb_bits_ok d
    · have : (do
          let i ← core.num.U64.MAX - 32#u64
          if r > i then ok core.num.U64.MAX else r + 32#u64) ⦃ _ => True ⦄ := by
        have := u64_max_val
        step*
      obtain ⟨b, hb, _⟩ := spec_returns this; exact ⟨b, hb⟩

theorem Integer.bits_ok (a : Integer) : ∃ b, Integer.bits a = ok b := by
  unfold Integer.bits
  obtain ⟨o, ho, _⟩ := spec_returns (int_small_spec a)
  simp only [ho, bind_ok]
  split
  · obtain ⟨l, hl, _⟩ := spec_returns (int_abs_spec a)
    simp only [hl, bind_ok]
    exact nat_bits_ok l
  · exact limb_bits_ok _

theorem Rational.bits_ok (a : Rational) : ∃ b, Rational.bits a = ok b := by
  unfold Rational.bits
  rw [Rational.numerator_spec, Rational.denominator_spec]
  obtain ⟨n, hn⟩ := Integer.bits_ok (Integer.ofInt a.toRat.num)
  obtain ⟨d, hd⟩ := Integer.bits_ok (Integer.ofInt (a.toRat.den : Int))
  simp only [hn, hd, bind_ok]
  have : (do
      let i2 ← core.num.U64.MAX - d
      if n > i2 then ok core.num.U64.MAX else n + d) ⦃ _ => True ⦄ := by
    have := u64_max_val
    step*
  obtain ⟨b, hb, _⟩ := spec_returns this; exact ⟨b, hb⟩

end num

theorem lit.Lit.bits_ok (l : lit.Lit) : ∃ b, lit.Lit.bits l = ok b := by
  unfold lit.Lit.bits
  cases l <;> simp only
  · exact ⟨_, rfl⟩
  · exact num.Integer.bits_ok _
  · exact num.Rational.bits_ok _
  · exact num.Rational.bits_ok _
  all_goals first
    | exact ⟨_, rfl⟩
    | simp [bitvec.BitVec.impl.size]

@[step] theorem lit.Lit.bits_spec (l : lit.Lit) : lit.Lit.bits l ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := lit.Lit.bits_ok l
  rw [hb]; simp

/-- `step`, and `split` where it stops at a conditional, as far as they go. -/
local macro "walk" : tactic =>
  `(tactic| repeat' (first | step | split))

/-! ## Small helpers, which answer -/

@[step] theorem lit.Lit.kind_spec (l : lit.Lit) : lit.Lit.kind l ⦃ _ => True ⦄ := by
  cases l <;> simp [lit.Lit.kind]

@[step] theorem litkind_eq_spec (a b : kind.LitKind) :
    kind.LitKind.Insts.CoreCmpPartialEqLitKind.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;>
    simp [kind.LitKind.Insts.CoreCmpPartialEqLitKind.eq, kind.LitKind.read_discriminant]

@[step] theorem evalop_eq_spec (a b : kind.EvalOp) :
    kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq a b ⦃ _ => True ⦄ := by
  simp [kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq]

@[step] theorem lit.Lit.int_arg_spec (args : Slice lit.Lit) (i : Usize) :
    lit.Lit.int_arg args i ⦃ _ => True ⦄ := by
  unfold lit.Lit.int_arg lit.Lit.arg
  by_cases h : i < Slice.len args
  · simp only [h, ite_true]
    step as ⟨l⟩
    cases l <;> simp [lit.Lit.as_int]
  · simp [h]

@[step] theorem num.Integer.fits_u32_ok_spec (a : num.Integer) :
    num.Integer.fits_u32 a ⦃ _ => True ⦄ := by
  rw [num.Integer.fits_u32_spec]; simp

@[step] theorem num.Integer.to_u32_ok_spec (a : num.Integer) :
    num.Integer.to_u32 a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr, _⟩ := num.Integer.to_u32_spec a
  rw [hr]; simp

@[step] theorem num.Integer.bits_spec (a : num.Integer) : num.Integer.bits a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := num.Integer.bits_ok a
  rw [hb]; simp

@[step] theorem num.Rational.numerator_ok_spec (a : num.Rational) :
    num.Rational.numerator a ⦃ _ => True ⦄ := by
  rw [num.Rational.numerator_spec]; simp

@[step] theorem num.Rational.denominator_ok_spec (a : num.Rational) :
    num.Rational.denominator a ⦃ _ => True ⦄ := by
  rw [num.Rational.denominator_spec]; simp

/-! ## What `builtin_literal` checks before evaluating -/

@[step] theorem lit.Lit.any_zero_loop_spec (args : Slice lit.Lit) (i : Usize) :
    lit.Lit.any_zero_loop args i ⦃ _ => True ⦄ := by
  generalize hn : args.length - i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  rw [lit.Lit.any_zero_loop]
  split
  · step as ⟨l, hl⟩
    step as ⟨b⟩
    split
    · simp
    · step as ⟨i3, hi3⟩
      exact ih _ (by scalar_tac) i3 rfl
  · simp

@[step] theorem lit.Lit.any_zero_spec (args : Slice lit.Lit) :
    lit.Lit.any_zero args ⦃ _ => True ⦄ := by
  unfold lit.Lit.any_zero; step*

@[step] theorem lit.Lit.bits_past_loop_spec (args : Slice lit.Lit) (integers : Bool)
    (limit : U64) (total : U128) (i : Usize) (ht : total.val ≤ limit.val) :
    lit.Lit.bits_past_loop args integers limit total i ⦃ _ => True ⦄ := by
  generalize hn : args.length - i.val = n
  induction n using Nat.strong_induction_on generalizing i total with
  | _ n ih =>
  rw [lit.Lit.bits_past_loop]
  split
  · step as ⟨l, hl⟩
    step as ⟨b⟩
    have hlow : (if integers = true then if i > 0#usize then if b > 0#u64 then b - 1#u64
        else ok b else ok b else ok b) ⦃ _ => True ⦄ := by
      split_ifs <;> step*
    obtain ⟨lower, hlower, _⟩ := spec_returns hlow
    rw [hlower]; simp only [bind_ok]
    step*
    all_goals first | rfl | skip
    all_goals scalar_tac
  · simp

@[step] theorem lit.Lit.bits_past_spec (args : Slice lit.Lit) (integers : Bool) (limit : U64) :
    lit.Lit.bits_past args integers limit ⦃ _ => True ⦄ := by
  unfold lit.Lit.bits_past
  exact lit.Lit.bits_past_loop_spec _ _ _ _ _ (by simp)

@[step] theorem lit.Lit.all_of_kind_loop_spec (args : Slice lit.Lit) (ka : kind.LitKind)
    (all : Bool) (i : Usize) : lit.Lit.all_of_kind_loop args ka all i ⦃ _ => True ⦄ := by
  generalize hn : args.length - i.val = n
  induction n using Nat.strong_induction_on generalizing i all with
  | _ n ih =>
  rw [lit.Lit.all_of_kind_loop]
  split
  · walk
    all_goals first | exact litkind_eq_spec _ _ | rfl | skip
    all_goals first | (simp; done) | scalar_tac
  · simp

@[step] theorem lit.Lit.all_of_kind_spec (args : Slice lit.Lit) (ka : kind.LitKind) :
    lit.Lit.all_of_kind args ka ⦃ _ => True ⦄ := by
  unfold lit.Lit.all_of_kind; step*

@[step] theorem lit.pow_bits_at_least_spec (b : U64) (e : U32) :
    lit.pow_bits_at_least b e ⦃ r => r.val < 2 ^ 97 ⦄ := by
  unfold lit.pow_bits_at_least
  split
  · simp [core.convert.num.FromU128U64.from_val_eq]; scalar_tac
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have h1 : i1.val < 2 ^ 64 := by
      simp [hi1, core.convert.num.FromU128U64.from_val_eq]; scalar_tac
    have h2 : i2.val < 2 ^ 32 := by
      simp [hi2, core.convert.num.FromU128U32.from_val_eq]; scalar_tac
    have hm : i1.val * i2.val < 2 ^ 96 :=
      calc i1.val * i2.val < 2 ^ 64 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ 96 := by norm_num
    step*

theorem lit.Lit.result_past_bits_ok (op : kind.EvalOp) (args : Slice lit.Lit) (limit : U64) :
    ∃ b, lit.Lit.result_past_bits op args limit = ok b := by
  have : lit.Lit.result_past_bits op args limit ⦃ _ => True ⦄ := by
    unfold lit.Lit.result_past_bits
    cases op <;> walk
    all_goals first | exact litkind_eq_spec _ _ | (simp; done)
  obtain ⟨b, hb, _⟩ := spec_returns this; exact ⟨b, hb⟩

end pathos_compiled_checker
