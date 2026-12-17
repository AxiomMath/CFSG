module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharP.Defs`

Lemmas about notions from `Mathlib.Algebra.CharP.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem pow_eq_one_of_pow_three_eq_zero {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (hp : 3 ≤ p) {N : R} (hN : N ^ 3 = 0) : (1 + N) ^ p = 1 := by
  rw [add_pow_char_of_commute p (Commute.one_left N), one_pow, pow_eq_zero_of_le hp hN, add_zero]

end CFSG
