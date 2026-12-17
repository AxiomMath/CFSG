module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Reverse`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Reverse` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial
variable {K : Type*} [Field K]

theorem coeff_zero_reverse_ne {p : K[X]} (hp : p ≠ 0) : p.reverse.coeff 0 ≠ 0 := by
  rw [coeff_zero_reverse]
  exact leadingCoeff_ne_zero.mpr hp

theorem reverse_C_mul (c : K) (f : K[X]) (hc : c ≠ 0) :
    (C c * f).reverse = C c * f.reverse := by
  rw [reverse, reverse, natDegree_C_mul hc, reflect_C_mul]

end

end CFSG
