module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Degree.Defs`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Degree.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

open scoped Pointwise in
open Polynomial in
lemma quad_natDegree (K : Type u) [Field K] (lam : K) :
    (X ^ 2 - C lam : K[X]).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_X_pow_sub_C]
  · simp

section

open Polynomial
variable {K : Type*} [Field K]

theorem isUnit_of_natDegree_eq_zero_of_ne_zero {g : K[X]} (hg : g ≠ 0)
    (hdeg : g.natDegree = 0) : IsUnit g := by
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg, hdeg]
  rfl

theorem monic_X_sub_one : (X - 1 : K[X]).Monic := by
  simpa using monic_X_sub_C (1 : K)

end

end CFSG
