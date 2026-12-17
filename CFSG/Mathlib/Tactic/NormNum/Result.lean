module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Star.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo

/-!
# Supplementary lemmas for `Mathlib.Tactic.NormNum.Result`

Lemmas about notions from `Mathlib.Tactic.NormNum.Result` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {K : Type} [Field K] [CharP K 2] [Finite K]

omit [CharP K 2] [Finite K] in
theorem zero_pow_two_pow (k : ℕ) : (0 : K) ^ 2 ^ k = 0 := zero_pow (pow_ne_zero _ two_ne_zero)

end

section

lemma pow_two_pow_eq_sq_of_cube {K : Type} [Field K] {μ : K} (hμ : μ ^ 3 = 1) {f : ℕ}
    (hf : 2 ^ f % 3 = 2) : μ ^ (2 ^ f) = μ ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ f = 3 * m + 2 := ⟨2 ^ f / 3, by omega⟩
  rw [hm, pow_add, pow_mul, hμ, one_pow, one_mul]

end

end CFSG
