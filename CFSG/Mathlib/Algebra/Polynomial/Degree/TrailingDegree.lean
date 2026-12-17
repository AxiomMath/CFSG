module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Degree.TrailingDegree`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Degree.TrailingDegree` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial
variable {K : Type*} [Field K]

theorem natTrailingDegree_eq_zero_of_coeff_zero_ne {p : K[X]} (h0 : p.coeff 0 ≠ 0) :
    p.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (Or.inr h0)

end

end CFSG
