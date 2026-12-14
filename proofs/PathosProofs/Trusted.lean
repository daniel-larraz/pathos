module
public import MiniChecker.Runtime
public import Mathlib.Data.Rat.Floor
public import PathosProofs.Num.Integer
public import PathosProofs.Num.Rational

/-!
# What the proofs trust about the checker's Rust: nothing more

Charon and Aeneas translate all of the compiled checker except `front.rs`,
which works on text and which the checking functions no longer call (the
names of constants are built in `native.rs` and proved,
Runtime/ConstNames.lean). The integers and rationals of `num.rs` are
limbs in Rust that Aeneas translates like the rest, and what they compute
is proved, not assumed:

* `Num/Defs.lean`: what a value of `num.Integer` and of `num.Rational`
  stands for (`toInt`, `toRat`) and the value for a number (`ofInt`,
  `ofRat`). An `Integer` is a sign and a bijective list of limbs, so
  `toInt` and `ofInt` are inverse to each other: a value is determined
  by its number and every integer has one. A `Rational` is a pair; the
  pair that `ofRat` gives is in lowest terms.
* `Num/Nat.lean`: the arithmetic on lists of limbs.
* `Num/Integer.lean`, `Num/Rational.lean`: the statements this file used
  to assume, under their old names (`num.Integer.add_spec`, ...), now
  theorems. Each function returns `ok`: Lean's semantics of the translated
  Rust has no running out of memory.

So a theorem of `PathosProofs` rests on Lean's own axioms, logos's and
what Charon and Aeneas did, and nothing else (`scripts/proofs-axioms`
checks that). The module stays for the modules that import it.
-/
