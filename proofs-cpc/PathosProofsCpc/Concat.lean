module
public import CpcChecker.Runtime
public import Cpc.Logos
import all Cpc.Logos
public import Cpc.SmtEval
import all Cpc.SmtEval
public import PathosProofs.Runtime.Builtins
public import PathosProofs.Runtime.Strings
public import PathosProofs.Runtime.StringLits
public import PathosProofsCpc.Arith
public import PathosProofsCpc.StrOps
public import PathosProofsCpc.Extract

/-!
# `eo::concat` (CPC only)

`eo::concat` of two strings or two binaries, as `Lit::evaluate` computes
it on literals, against logos's `__eo_concat`. `builtin_literal` refuses
strings whose lengths, or binaries whose widths, add up past `u32::MAX`
(`concat_past_limit`) before evaluating, so the runtime's sum of the
widths never wraps and its sum of the lengths never overflows.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-! ## The runtime's pieces -/

/-- `append`'s loop from `i` on: the code points of `from` from `i` on,
after those of `to`. -/
theorem append_loop_spec (src : Slice Std.U32) (n : Nat) :
    ∀ (dst : alloc.vec.Vec Std.U32) (i : Std.Usize), src.length - i.val = n →
      i.val ≤ src.length → dst.length + (src.length - i.val) ≤ Usize.max →
      eostring.append_loop dst src i ⦃ r => r.val = dst.val ++ src.val.drop i.val ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro dst i hn hi hmax
  rw [eostring.append_loop]
  split
  · rename_i hlt
    have hi' : i.val < src.length := by scalar_tac
    step as ⟨c, hc⟩
    step with alloc.vec.Vec.push_spec dst c (by scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k, hk⟩
    apply WP.spec_mono (ih _ (by scalar_tac) v1 k rfl (by scalar_tac) (by simp [hv1]; scalar_tac))
    intro r hr
    rw [hr, hv1, show k.val = i.val + 1 by scalar_tac, List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hi', hc]
    rfl
  · rename_i hge
    have : src.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]

/-- `EoString::concat` of two strings whose lengths add up to a `usize`:
the code points of both. -/
theorem eostring_concat_spec (a b : eostring.EoString)
    (h : a.val.length + b.val.length ≤ Usize.max) :
    eostring.EoString.concat a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold eostring.EoString.concat
  simp only [eostring.append]
  step as ⟨k, hk⟩
  step with append_loop_spec (alloc.vec.Vec.deref a) _ (alloc.vec.Vec.with_capacity Std.U32 k)
    0#usize rfl (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref])
    as ⟨v1, hv1⟩
  step with append_loop_spec (alloc.vec.Vec.deref b) _ v1 0#usize rfl (by simp)
    (by simp [hv1, alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref]; scalar_tac) as ⟨v2, hv2⟩
  rw [hv2, hv1]
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref]

/-- `BitVec::concat` of two binaries whose widths add up to a `u32`. -/
theorem bv_concat_spec (b1 b2 : bitvec.BitVec)
    (h : b1.size.val + b2.size.val ≤ 4294967295) :
    bitvec.BitVec.concat b1 b2 ⦃ r => r = Tree.bvOf (b1.size.val + b2.size.val : Int)
      ((b1.value.toInt * 2 ^ b2.size.val + b2.value.toInt) %
        2 ^ (b1.size.val + b2.size.val)) ⦄ := by
  unfold bitvec.BitVec.concat
  have hw : (core.num.U32.wrapping_add b1.size b2.size).val = b1.size.val + b2.size.val := by
    rw [core.num.U32.wrapping_add_val_eq,
      show UScalar.size UScalarTy.U32 = 2 ^ 32 by
        simp [UScalar.size_UScalarTyU32, U32.size_def, U32.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [lift, Std.bind_ok, bitvec_pow2_spec, num.Integer.mul_spec, num.Integer.add_spec,
    num.Integer.toInt_ofInt, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec, WP.spec_ok,
    Tree.bvOf, bitvec.BitVec.mk.injEq, hw]
  refine ⟨?_, ?_⟩
  · apply UScalar.eq_of_val_eq
    rw [hw, Tree.u32Wrap_val _ (by omega)]
    omega
  · congr 2

/-- What `concat_past_limit` says of two literals that stand for terms:
two strings whose lengths, or two binaries whose widths, add up past
`u32::MAX`, or a first string longer than that, which it reports before
it looks at the second literal. -/
def concatPast : lit.Lit → lit.Lit → Bool
  | lit.Lit.Str a, lit.Lit.Str b => decide (4294967295 < a.val.length + b.val.length)
  | lit.Lit.Str a, _ => decide (4294967295 < a.val.length)
  | lit.Lit.Binary b1, lit.Lit.Binary b2 => decide (4294967295 < b1.size.val + b2.size.val)
  | _, _ => false

/-- `scalar_tac`, with `u32::MAX` as a number. -/
local macro "max_tac" : tactic =>
  `(tactic| (simp only [show U32.rMax = 4294967295 from rfl] at *; scalar_tac))

theorem concat_past_limit_spec (args : Slice lit.Lit) {l1 l2 : lit.Lit}
    (hargs : args.val = [l1, l2]) (ht1 : TermLit l1) (ht2 : TermLit l2) :
    lit.Lit.concat_past_limit args ⦃ b => b = concatPast l1 l2 ⦄ := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have hne : core.slice.Slice.is_empty args = ok false := by
    simp [core.slice.Slice.is_empty, hargs]
  have h0 : Slice.index_usize args 0#usize = ok l1 := by simp [Slice.index_usize, hargs]
  have h1 : ∀ i : Std.Usize, i.val = 1 → Slice.index_usize args i = ok l2 := by
    intro i hi; simp [Slice.index_usize, hargs, hi]
  have hexit : ∀ ka t (i : Std.Usize), i.val = 2 →
      lit.Lit.concat_past_limit_loop args ka t i = ok false := by
    intro ka t i hi
    rw [lit.Lit.concat_past_limit_loop]
    simp [hlen, show ¬ i < 2#usize by scalar_tac]
  unfold lit.Lit.concat_past_limit
  simp only [hne, h0, Std.bind_ok, Bool.false_eq_true, ite_false]
  cases l1 <;> simp only [TermLit] at ht1 <;> simp only [lit.Lit.kind, Std.bind_ok] <;>
    rw [lit.Lit.concat_past_limit_loop] <;>
    simp [hlen, h0, lit.Lit.kind, litkind_ne_self', concatPast, lift,
      eostring.EoString.len, alloc.vec.Vec.len, bitvec.BitVec.impl.size]
  case Binary b1 =>
    step as ⟨t1, ht1v⟩
    simp only [core.convert.num.FromU64U32.from_val_eq] at ht1v
    split
    · exfalso; max_tac
    step as ⟨i1, hi1⟩
    rw [lit.Lit.concat_past_limit_loop]
    simp only [hlen, h1 i1 (by scalar_tac), show i1 < 2#usize by max_tac, ite_true, Std.bind_ok]
    cases l2 <;> simp only [TermLit] at ht2 <;>
      simp [lit.Lit.kind, litkind_ne_self', litkind_ne, lift, bitvec.BitVec.impl.size]
    step as ⟨t2, ht2v⟩
    simp only [core.convert.num.FromU64U32.from_val_eq] at ht2v
    split
    · simp; max_tac
    · step as ⟨i2, hi2⟩
      rw [hexit _ _ i2 (by scalar_tac)]
      simp; max_tac
  case Str a =>
    split
    · cases l2 <;> simp <;> max_tac
    step as ⟨t1, ht1v⟩
    simp only [core.convert.num.FromU64U32.from_val_eq] at ht1v
    split
    · exfalso; max_tac
    step as ⟨i1, hi1⟩
    rw [lit.Lit.concat_past_limit_loop]
    simp only [hlen, h1 i1 (by scalar_tac), show i1 < 2#usize by max_tac, ite_true, Std.bind_ok]
    cases l2 <;> simp only [TermLit] at ht2 <;>
      simp [lit.Lit.kind, litkind_ne_self', litkind_ne, lift, eostring.EoString.len,
        alloc.vec.Vec.len] <;> try max_tac
    split
    · simp; max_tac
    step as ⟨t2, ht2v⟩
    simp only [core.convert.num.FromU64U32.from_val_eq] at ht2v
    split
    · simp; max_tac
    · step as ⟨i2, hi2⟩
      rw [hexit _ _ i2 (by scalar_tac)]
      simp; max_tac


/-! ## `Lit::evaluate` -/

/-- What `Lit::evaluate` gives for `eo::concat` on two literals that stand
for terms, within the limit: the code points of both strings, or the
binary of both widths. -/
def ConcatOut : lit.Lit → lit.Lit → Option lit.Lit → Prop
  | lit.Lit.Str a, lit.Lit.Str b, o => ∃ r, o = some (lit.Lit.Str r) ∧ r.val = a.val ++ b.val
  | lit.Lit.Binary b1, lit.Lit.Binary b2, o =>
    o = some (lit.Lit.Binary (Tree.bvOf (b1.size.val + b2.size.val : Int)
      ((b1.value.toInt * 2 ^ b2.size.val + b2.value.toInt) % 2 ^ (b1.size.val + b2.size.val))))
  | _, _, o => o = none

theorem fold_str_concat (args : Slice lit.Lit) (a b : eostring.EoString)
    (hlen : Slice.len args = 2#usize)
    (h1 : ∀ i : Std.Usize, i.val = 1 → Slice.index_usize args i = ok (lit.Lit.Str b))
    (h : a.val.length + b.val.length ≤ Usize.max) :
    lit.Lit.fold_str kind.EvalOp.Concat a args ⦃ o =>
      ConcatOut (lit.Lit.Str a) (lit.Lit.Str b) o ⦄ := by
  unfold lit.Lit.fold_str lit.Lit.fold_str_loop
  simp only [hlen, h1 1#usize (by simp), lit.Lit.as_str, eostring_clone_eq, Std.bind_ok,
    show (1#usize : Std.Usize) < 2#usize by decide, ite_true]
  step with eostring_concat_spec a b h as ⟨r, hr⟩
  step as ⟨k, hk⟩
  unfold lit.Lit.fold_str_loop
  simp [hlen, show ¬ k < 2#usize by scalar_tac, ConcatOut, hr]

theorem fold_bv_concat (args : Slice lit.Lit) (c1 c2 : bitvec.BitVec)
    (hlen : Slice.len args = 2#usize)
    (h1 : ∀ i : Std.Usize, i.val = 1 → Slice.index_usize args i = ok (lit.Lit.Binary c2))
    (h : c1.size.val + c2.size.val ≤ 4294967295) :
    lit.Lit.fold_bv kind.EvalOp.Concat kind.LitKind.Binary c1 args ⦃ o =>
      ConcatOut (lit.Lit.Binary c1) (lit.Lit.Binary c2) o ⦄ := by
  unfold lit.Lit.fold_bv lit.Lit.fold_bv_loop0
  simp [hlen, h1 1#usize (by simp), lit.Lit.as_bv, bitvec.BitVec.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU32.clone, num.Integer.clone_spec]
  simp only [lift, Std.bind_ok]
  step with bv_concat_spec { size := c1.size, value := c1.value } c2 h as ⟨r, hr⟩
  step as ⟨k, hk⟩
  unfold lit.Lit.fold_bv_loop0
  simp [hlen, show ¬ k < 2#usize by scalar_tac, lit.Lit.bitvec,
    kind.LitKind.Insts.CoreCmpPartialEqLitKind.eq, kind.LitKind.read_discriminant, ConcatOut, hr]

/-- `Lit::evaluate` of `eo::concat` on two literals that stand for terms,
within the limit. -/
theorem lit_evaluate_concat (args : Slice lit.Lit) {l1 l2 : lit.Lit}
    (hargs : args.val = [l1, l2]) (ht1 : TermLit l1) (ht2 : TermLit l2)
    (hlim : concatPast l1 l2 = false) :
    lit.Lit.evaluate kind.EvalOp.Concat args ⦃ o => ConcatOut l1 l2 o ⦄ := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have h0 : Slice.index_usize args 0#usize = ok l1 := by simp [Slice.index_usize, hargs]
  have hl2 : Slice.length args = 2 := by simp [Slice.length, hargs]
  have h1 : ∀ i : Std.Usize, i.val = 1 → Slice.index_usize args i = ok l2 := by
    intro i hi; simp [Slice.index_usize, hargs, hi]
  unfold lit.Lit.evaluate lit.Lit.all_of_kind lit.Lit.all_of_kind_loop
  cases l1 <;> cases l2 <;> simp only [TermLit] at ht1 ht2 <;>
  first
  | (simp [hl2, h0, hlen, lit.Lit.kind, litkind_ne_self']
     step as ⟨i1, hi1⟩
     unfold lit.Lit.all_of_kind_loop
     have hlt : i1 < 2#usize := by scalar_tac
     simp [hlen, hlt, h1 i1 (by scalar_tac), lit.Lit.kind, litkind_ne]
     step as ⟨i2, hi2⟩
     rw [all_of_kind_loop_exit args _ _ i2 (by scalar_tac)]
     simp [ConcatOut])
  | (simp [hl2, h0, hlen, lit.Lit.kind, litkind_ne_self']
     step as ⟨i1, hi1⟩
     unfold lit.Lit.all_of_kind_loop
     have hlt : i1 < 2#usize := by scalar_tac
     simp [hlen, hlt, h1 i1 (by scalar_tac), lit.Lit.kind, litkind_ne_self']
     step as ⟨i2, hi2⟩
     rw [all_of_kind_loop_exit args _ _ i2 (by scalar_tac)]
     simp only [lit.Lit.evaluate_nary, h0, Std.bind_ok, ite_true]
     first
     | (unfold lit.Lit.fold_bool lit.Lit.fold_bool_loop
        simp [hlen, h1 1#usize (by simp), lit.Lit.as_bool]
        step as ⟨j, hj⟩
        unfold lit.Lit.fold_bool_loop
        have hj2 : ¬ j < 2#usize := by scalar_tac
        simp [hlen, hj2, ConcatOut])
     | (unfold lit.Lit.fold_int lit.Lit.fold_int_loop
        simp [hlen, h1 1#usize (by simp), lit.Lit.as_int, num.Integer.clone_spec]
        step as ⟨j, hj⟩
        unfold lit.Lit.fold_int_loop
        have hj2 : ¬ j < 2#usize := by scalar_tac
        simp [hlen, hj2, ConcatOut])
     | (unfold lit.Lit.fold_rat lit.Lit.fold_rat_loop
        simp [hlen, h1 1#usize (by simp), lit.Lit.as_rat, num.Rational.clone_spec]
        step as ⟨j, hj⟩
        unfold lit.Lit.fold_rat_loop
        have hj2 : ¬ j < 2#usize := by scalar_tac
        simp [hlen, hj2, ConcatOut])
     | exact fold_str_concat args _ _ hlen h1 (by simp [concatPast] at hlim; scalar_tac)
     | exact fold_bv_concat args _ _ hlen h1 (by simp [concatPast] at hlim; omega))

/-! ## logos's `__eo_concat` -/

theorem eo_concat_str (s1 s2 : List Nat) :
    Eo.__eo_concat (Eo.Term.String s1) (Eo.Term.String s2) = Eo.Term.String (s1 ++ s2) := by
  simp only [Eo.__eo_concat]
  rfl

/-- `eo::concat` of two binaries whose widths add up to a `u32`: the first
shifted past the second. -/
theorem eo_concat_bin {w1 n1 w2 n2 : Int} (h1 : Tree.okBv w1 n1) (h2 : Tree.okBv w2 n2)
    (hw : w1 + w2 < 2 ^ 32) :
    Eo.__eo_concat (Eo.Term.Binary w1 n1) (Eo.Term.Binary w2 n2) =
      Eo.Term.Binary (w1 + w2) ((n1 * 2 ^ w2.toNat + n2) % 2 ^ (w1 + w2).toNat) ∧
    Tree.okBv (w1 + w2) ((n1 * 2 ^ w2.toNat + n2) % 2 ^ (w1 + w2).toNat) := by
  obtain ⟨hw10, -, -, -⟩ := h1
  obtain ⟨hw20, -, -, -⟩ := h2
  have hpos : (0 : Int) < 2 ^ (w1 + w2).toNat := by positivity
  refine ⟨?_, by omega, hw, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  have hp : ∀ w : Int, 0 ≤ w → SmtEval.native_int_pow2 w = 2 ^ w.toNat := by
    intro w hw0
    simp [SmtEval.native_int_pow2, SmtEval.native_zexp_total, show ¬ w < 0 by omega]
  simp [Eo.__eo_concat, Eo.__eo_mk_binary, SmtEval.native_ite, SmtEval.native_zleq,
    SmtEval.native_zplus, SmtEval.native_binary_concat, SmtEval.native_zmult,
    SmtEval.native_mod_total, hp w2 hw20, hp (w1 + w2) (by omega), show 0 ≤ w1 + w2 by omega]

/-! ## `builtin_literal` and the builtin -/

/-- `builtin_literal` for `eo::concat`: the limit on widths and lengths,
the limit on bits (`result_past_bits`), then the literals evaluated. -/
theorem Store.builtin_literal_concat (s : Store) (args : Slice Term) :
    Store.builtin_literal s kind.EvalOp.Concat args = (do
      let o ← Store.literals s args
      match o with
      | none =>
        let t ← Store.stuck s
        ok (core.result.Result.Ok t, s)
      | some lits =>
        let b1 ← lit.Lit.concat_past_limit (alloc.vec.Vec.deref lits)
        if b1 then ok (core.result.Result.Err CheckError.Limit, s)
        else
          let b2 ← lit.Lit.result_past_bits kind.EvalOp.Concat (alloc.vec.Vec.deref lits)
            s.limits.bits
          if b2 then ok (core.result.Result.Err CheckError.Limit, s)
          else
            let o1 ← lit.Lit.evaluate kind.EvalOp.Concat (alloc.vec.Vec.deref lits)
            match o1 with
            | none =>
              let t ← Store.stuck s
              ok (core.result.Result.Ok t, s)
            | some literal => Store.literal s literal) := by
  have e1 : kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq kind.EvalOp.Concat kind.EvalOp.Extract =
      ok false := by
    simp [kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq, kind.EvalOp.read_discriminant]
  have e2 : kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq kind.EvalOp.Concat kind.EvalOp.Concat =
      ok true := by
    simp [kind.EvalOp.Insts.CoreCmpPartialEqEvalOp.eq]
  unfold Store.builtin_literal
  simp only [Store.builtin_boolean_other s kind.EvalOp.Concat args rfl, e1, e2, Std.bind_ok,
    Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- `eo::concat` on handles of two terms: logos's `__eo_concat`, or the
limit on widths and lengths. -/
theorem Store.builtin_spec_concat (s : Store) (args : Slice Term) {a b : Term} {x y : Eo.Term}
    (hargs : args.val = [a, b]) (ha : s.Rep a x) (hb : s.Rep b y)
    (hinv : s.Inv) (h64 : Platform64) :
    Store.builtin_core s kind.EvalOp.Concat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_concat x y)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
  have htakes : Store.takes kind.EvalOp.Concat 2#usize = ok true := by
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
    step with Store.any_stuck_two hargs ha hb as ⟨b1, hb1⟩
    subst hb1
    by_cases hx : x = Eo.Term.Stuck
    · subst hx
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_concat Eo.Term.Stuck y = Eo.Term.Stuck := by simp [Eo.__eo_concat]
      rw [this]; exact hinv.rep_stuck
    by_cases hy : y = Eo.Term.Stuck
    · subst hy
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_concat x Eo.Term.Stuck = Eo.Term.Stuck := by
        unfold Eo.__eo_concat; split <;> simp_all
      rw [this]; exact hinv.rep_stuck
    simp only [hx, hy, decide_false, Bool.or_false, Bool.false_eq_true, ite_false,
      kind.EvalOp.is_list_op, Std.bind_ok]
    rw [Store.builtin_literal_concat]
    step with Store.literals_two s args hargs ha.lt hb.lt as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_concat x y = Eo.Term.Stuck := by
        unfold Eo.__eo_concat
        split
        · exact absurd ⟨⟨_, Store.rep_string_data ha⟩, ⟨_, Store.rep_string_data hb⟩⟩ ho
        · exact absurd ⟨⟨_, Store.rep_binary_data ha⟩, ⟨_, Store.rep_binary_data hb⟩⟩ ho
        · rfl
      rw [this]; exact hinv.rep_stuck
    | some v =>
      obtain ⟨l1, l2, hv, hd1, hd2⟩ := ho
      simp only
      have hx' := Store.rep_lit ha hd1
      have hy' := Store.rep_lit hb hd2
      have ht1 : TermLit l1 := by
        rcases hx' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;>
          trivial
      have ht2 : TermLit l2 := by
        rcases hy' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;>
          trivial
      have hvd : (alloc.vec.Vec.deref v).val = [l1, l2] := by simp [alloc.vec.Vec.deref, hv]
      step with concat_past_limit_spec (alloc.vec.Vec.deref v) hvd ht1 ht2 as ⟨p, hp⟩
      subst hp
      cases hpast : concatPast l1 l2
      case true =>
        simp only [ite_true, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, trivial⟩
      simp only [Bool.false_eq_true, ite_false]
      -- `result_past_bits` refuses binaries whose widths add up past `limits.bits`
      obtain ⟨bp, hbp⟩ := lit.Lit.result_past_bits_ok kind.EvalOp.Concat (alloc.vec.Vec.deref v)
        s.limits.bits
      rw [hbp]; simp only [Std.bind_ok]
      split
      · simp only [WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, trivial⟩
      step with lit_evaluate_concat (alloc.vec.Vec.deref v) hvd ht1 ht2 hpast as ⟨o1, ho1⟩
      rcases hx' with ⟨b1, rfl, rfl⟩ | ⟨i1, rfl, rfl⟩ | ⟨q1, rfl, rfl⟩ | ⟨s1, rfl, rfl⟩ |
          ⟨w1, n1, rfl, rfl, hok1⟩ <;>
        rcases hy' with ⟨b2, rfl, rfl⟩ | ⟨i2, rfl, rfl⟩ | ⟨q2, rfl, rfl⟩ | ⟨s2, rfl, rfl⟩ |
          ⟨w2, n2, rfl, rfl, hok2⟩ <;>
        first
        | (simp only [ConcatOut] at ho1
           subst ho1
           simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
           exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_concat] using hinv.rep_stuck⟩)
        | (obtain ⟨r, rfl, hr⟩ := ho1
           have hok1 : Tree.okStr s1 := by
             simpa [Embed.embedded_emb_Term, Embed.emb_Term] using ha.2
           have hok2 : Tree.okStr s2 := by
             simpa [Embed.embedded_emb_Term, Embed.emb_Term] using hb.2
           have hc1 := Store.rep_string_chars ha
           have hc2 := Store.rep_string_chars hb
           have hl1 : (Tree.strOf s1).val.length = s1.length := by
             rw [← List.length_map (f := fun c : Std.U32 => c.val), hc1]
           have hl2 : (Tree.strOf s2).val.length = s2.length := by
             rw [← List.length_map (f := fun c : Std.U32 => c.val), hc2]
           have hl : s1.length + s2.length ≤ 4294967295 := by
             simp only [concatPast, decide_eq_false_iff_not, not_lt] at hpast
             omega
           have hmap : r.val.map (fun c => c.val) = s1 ++ s2 := by
             rw [hr, List.map_append, hc1, hc2]
           have hrs : r = Tree.strOf (s1 ++ s2) := by
             apply alloc.vec.Vec.ext
             rw [← hmap, Tree.strOf_map_val _ r.property]
           have hok : Tree.okStr (s1 ++ s2) := by
             refine ⟨?_, ?_⟩
             · simp only [List.length_append]; scalar_tac
             · intro c hc
               rcases List.mem_append.mp hc with hc | hc
               · exact hok1.2 c hc
               · exact hok2.2 c hc
           simp only
           rw [hrs, eo_concat_str]
           exact Store.literal_string_spec s _ hok hinv h64)
        | (have e1 := Tree.bvW_bvOf w1 n1 hok1
           have e2 := Tree.bvW_bvOf w2 n2 hok2
           simp only [Tree.bvW] at e1 e2
           have hl : (Tree.bvOf w1 n1).size.val + (Tree.bvOf w2 n2).size.val ≤ 4294967295 := by
             simp only [concatPast, decide_eq_false_iff_not, not_lt] at hpast
             exact hpast
           have hw10 := hok1.1
           have hw20 := hok2.1
           obtain ⟨he, hok⟩ := eo_concat_bin hok1 hok2 (by omega)
           simp only [ConcatOut] at ho1
           subst ho1
           have hs1 : (Tree.bvOf w1 n1).size.val = w1.toNat := by omega
           have hs2 : (Tree.bvOf w2 n2).size.val = w2.toNat := by omega
           have hv1 : (Tree.bvOf w1 n1).value.toInt = n1 := by
             simp [Tree.bvOf, num.Integer.toInt_ofInt]
           have hv2 : (Tree.bvOf w2 n2).value.toInt = n2 := by
             simp [Tree.bvOf, num.Integer.toInt_ofInt]
           have hsum : w1.toNat + w2.toNat = (w1 + w2).toNat := by omega
           have hcast : ((w1.toNat : Nat) : Int) + ((w2.toNat : Nat) : Int) = w1 + w2 := by omega
           dsimp only
           rw [hs1, hs2, hv1, hv2, hcast, hsum, he]
           exact Store.literal_binary_spec s _ _ hok hinv h64)

end pathos_compiled_checker
