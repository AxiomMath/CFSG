module

public import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Supplementary lemmas for `Mathlib.Algebra.Order.Group.Unbundled.Int`

Lemmas about notions from `Mathlib.Algebra.Order.Group.Unbundled.Int` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem not_dvd_of_abs_lt {N z : ℤ} (hz : z ≠ 0) (h : |z| < N) : ¬ N ∣ z :=
  fun hd => hz (Int.eq_zero_of_abs_lt_dvd hd h)

end CFSG
