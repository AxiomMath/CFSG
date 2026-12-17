module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix Polynomial
variable {F : Type*} [Field F]

theorem charpoly_eq_three (M : Matrix (Fin 3) (Fin 3) F) :
    M.charpoly = X ^ 3 + C (M.charpoly.coeff 2) * X ^ 2 + C (M.charpoly.coeff 1) * X +
      C (M.charpoly.coeff 0) := by
  have h := (Matrix.charpoly_monic M).as_sum
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  conv_lhs => rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  ring

end

end CFSG
