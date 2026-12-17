module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.FieldTheory.KummerPolynomial

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Basic`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial
variable {F : Type} [Field F]

theorem quad_ne_zero' : (X ^ 2 + X + 1 : F[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : F[X] => p.coeff 0) h
  simp at this

end

section

open Polynomial
variable {K : Type*} [Field K] {c : K}

theorem irreducible_X_pow_three_sub_C (hc : ∀ x : K, x ^ 3 ≠ c) :
    Irreducible (X ^ 3 - C c : K[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_pow_sub_C]
    simp
  · intro x hx
    apply hc x
    simpa [IsRoot, sub_eq_zero] using hx

end

section

section

open Polynomial
variable {K : Type} [Field K]

theorem phi_ne : (X ^ 2 + X + 1 : K[X]) ≠ X - 1 := fun e => by
  have h2 : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by compute_degree!
  have h1 : (X - 1 : K[X]).natDegree = 1 := by compute_degree!
  rw [e, h1] at h2
  omega

end

section

open scoped Matrix
open Polynomial
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
theorem irreducible_X_sub_one : Irreducible (X - 1 : K[X]) := by
  simpa using irreducible_X_sub_C (1 : K)

end

end

end CFSG
