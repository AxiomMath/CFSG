module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.FieldTheory.Perfect

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.Perfect`

Lemmas about notions from `Mathlib.FieldTheory.Perfect` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem frobeniusEquiv_pow_apply {K : Type} [Field K] [Finite K] [CharP K 2] (n : ℕ) (c : K) :
    (frobeniusEquiv K 2 ^ n) c = c ^ 2 ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, ih, frobeniusEquiv_def, ← pow_mul, ← pow_succ]

end CFSG
