module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Kronecker`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Kronecker` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem fin_two_mul_self {F : Type} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem mul_self_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem trace_eq_zero_of_cube {k : Type} [Field k] {U : Matrix (Fin 3) (Fin 3) k}
    (hU3 : U ^ 3 = 1) (hdet : U.det = 1)
    (hns : ∀ a : k, U ≠ a • (1 : Matrix (Fin 3) (Fin 3) k)) : U.trace = 0 := by
  have hcp := Matrix.aeval_self_charpoly U
  have hmon := Matrix.charpoly_monic U
  have hdeg : U.charpoly.natDegree = 3 := by
    simp [Matrix.charpoly_natDegree_eq_dim U]
  have hc3 : U.charpoly.coeff 3 = 1 := by
    have := hmon.coeff_natDegree
    rwa [hdeg] at this
  have hc2 : U.charpoly.coeff 2 = - U.trace := by
    have := Matrix.trace_eq_neg_charpoly_coeff U
    simp at this
    rw [this]; ring
  have hc0 : U.charpoly.coeff 0 = -1 := by
    have := Matrix.det_eq_sign_charpoly_coeff U
    rw [hdet] at this
    simp at this
    linear_combination this
  rw [Polynomial.aeval_eq_sum_range, hdeg] at hcp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc3, hc2, hc0, pow_zero,
    pow_one, hU3] at hcp
  have h1 : U.charpoly.coeff 1 • U = U.trace • U ^ 2 := by
    rw [← sub_eq_zero, ← hcp]
    module
  have h2 : U.charpoly.coeff 1 • U ^ 2 = U.trace • (1 : Matrix (Fin 3) (Fin 3) k) := by
    have := congrArg (U * ·) h1
    simp only [mul_smul_comm, ← pow_succ', hU3] at this
    simpa [pow_two] using this
  have h3 : U.charpoly.coeff 1 • (1 : Matrix (Fin 3) (Fin 3) k) = U.trace • U := by
    have := congrArg (U * ·) h2
    simp only [mul_smul_comm, ← pow_succ', hU3, mul_one] at this
    simpa using this
  by_contra ht
  apply hns (U.charpoly.coeff 1 / U.trace)
  calc U = U.trace⁻¹ • (U.trace • U) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = U.trace⁻¹ • (U.charpoly.coeff 1 • (1 : Matrix (Fin 3) (Fin 3) k)) := by rw [h3]
    _ = _ := by rw [smul_smul, div_eq_inv_mul]

section

open Matrix
variable {F : Type} [Field F]

theorem sq_eq (B : Matrix (Fin 2) (Fin 2) F) (hB : B.det = 1) :
    B * B = B.trace • B - 1 := by
  rw [Matrix.det_fin_two] at hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> grind

end

section

open scoped Matrix
open Matrix
variable {F : Type*} [Field F]

theorem cayley_hamilton_two (M : Matrix (Fin 2) (Fin 2) F) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem det_smul_one_add_smul (M : Matrix (Fin 2) (Fin 2) F) (a b : F) :
    (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • M).det =
      a ^ 2 + a * b * M.trace + b ^ 2 * M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp
  ring

end

section

lemma gl2t_cayley_hamilton {K : Type} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) :
    g * g = g.trace • g - g.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

section

open Matrix
variable {K : Type*} [Field K] [CharP K 2]

theorem mat2_sq_eq_trace_smul_add_one {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1) :
    M ^ 2 = M.trace • M + 1 := by
  rw [Matrix.det_fin_two] at hM
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first
      | ring1
      | linear_combination (-1 : K) * hM - h2

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem det_sub_one_eq_trace_of_det_eq_one [CharP F 2] (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det = 1) :
    (M - 1).det = M.trace := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), CharTwo.sub_eq_add]
  have hM' : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hM
    rw [CharTwo.sub_eq_add] at hM
    exact hM
  have h3 : M 0 0 * M 1 1 + M 0 1 * M 1 0 + 1 = 0 := by
    rw [hM']
    exact CharTwo.add_self_eq_zero 1
  linear_combination h3

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.RankThreeUC.S15.F1Proof
open Matrix
variable {F : Type} [Field F]

public theorem polarize (A B : Matrix (Fin 2) (Fin 2) F) :
    A * B + B * A = A.trace • B + B.trace • A +
      ((A * B).trace - A.trace * B.trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end CFSG.LocalAnalysis.RankThreeUC.S15.F1Proof

namespace CFSG.ClassicalInvolution.Q3.TL4.MF163
open Matrix
variable {K : Type*} [Field K]

end CFSG.ClassicalInvolution.Q3.TL4.MF163

namespace CFSG.HardMathSupport.Seitz.TrialityOdd.Proving
open Matrix
variable {F : Type*} [Field F]

public theorem det_smul_one_add_smul (a b : F) (Y : Matrix (Fin 2) (Fin 2) F) :
    (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • Y).det =
      a ^ 2 + a * b * Y.trace + b ^ 2 * Y.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

end CFSG.HardMathSupport.Seitz.TrialityOdd.Proving
