module

public import Mathlib.Algebra.Ring.GeomSum

/-!
# Supplementary lemmas for `Mathlib.Algebra.BigOperators.RingEquiv`

Lemmas about notions from `Mathlib.Algebra.BigOperators.RingEquiv` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Finset in
theorem self_mul_geom_sum {R : Type*} [Ring R] {x : R} {n : ℕ} (hx : x ^ n = 1) :
    x * ∑ i ∈ range n, x ^ i = ∑ i ∈ range n, x ^ i := by
  have h := mul_geom_sum x n
  rw [hx, sub_self, sub_mul, one_mul, sub_eq_zero] at h
  exact h

end CFSG
