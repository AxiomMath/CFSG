module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Supplementary lemmas for `Mathlib.RingTheory.TensorProduct.MvPolynomial`

Lemmas about notions from `Mathlib.RingTheory.TensorProduct.MvPolynomial` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial Module
variable {K : Type} [Field K] [Finite K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Finite K] [CharP K 2] [FiniteDimensional K V] in
theorem aeval_mem {x : V ≃ₗ[K] V} {R : Submodule K V} (hR : ∀ r ∈ R, x r ∈ R)
    (f : K[X]) {r : V} (hr : r ∈ R) : aeval x.toLinearMap f r ∈ R := by
  induction f using Polynomial.induction_on' generalizing r with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact R.add_mem (hp hr) (hq hr)
  | monomial n c =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    refine R.smul_mem _ ?_
    clear c
    induction n generalizing r with
    | zero => simpa using hr
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (hR r hr)

end

end CFSG
