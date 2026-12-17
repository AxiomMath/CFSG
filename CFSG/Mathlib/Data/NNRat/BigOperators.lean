module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.NNRat.BigOperators`

Lemmas about notions from `Mathlib.Data.NNRat.BigOperators` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem levTwoS2b_dot_add_self (n : ℕ) {a b : Fin n} (hab : a ≠ b) (s t : ℤ) :
    ∑ c, (((Pi.single a s + Pi.single b t : Fin n → ℤ) c : ℚ) *
      ((Pi.single a s + Pi.single b t : Fin n → ℤ) c : ℚ)) =
      (s : ℚ) * (s : ℚ) + (t : ℚ) * (t : ℚ) := by
  simp only [Pi.add_apply, Int.cast_add, add_mul, mul_add, Finset.sum_add_distrib]
  simp [Pi.single_apply, hab, Ne.symm hab]

end CFSG
