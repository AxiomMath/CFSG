module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.NonsingularInverse` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma fepome_conj_J_relation {K : Type} [Field K] {m : ℕ} (σ : K →+* K)
    (J : Matrix (Fin m) (Fin m) K) (A B : Matrix (Fin m) (Fin m) K)
    (hAB : A * B = 1) (hC : (A.map σ).transpose * J * A = 1) :
    J = (A.map σ).transpose⁻¹ * B ∧
      (B.map σ).transpose = (A.map σ).transpose⁻¹ := by
  have hABσ : (A.map σ) * (B.map σ) = 1 := by
    rw [← Matrix.map_mul, hAB]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hunit : IsUnit ((A.map σ).transpose).det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse hABσ
  have hBinv : (B.map σ).transpose = (A.map σ).transpose⁻¹ := by
    have h1 : (B.map σ).transpose * (A.map σ).transpose = 1 := by
      rw [← Matrix.transpose_mul, hABσ, Matrix.transpose_one]
    have hA'A : (A.map σ).transpose * ((A.map σ).transpose)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hunit
    calc (B.map σ).transpose
        = (B.map σ).transpose * ((A.map σ).transpose * ((A.map σ).transpose)⁻¹) := by
          rw [hA'A, Matrix.mul_one]
      _ = ((B.map σ).transpose * (A.map σ).transpose) * ((A.map σ).transpose)⁻¹ := by
          rw [Matrix.mul_assoc]
      _ = ((A.map σ).transpose)⁻¹ := by rw [h1, Matrix.one_mul]
  refine ⟨?_, hBinv⟩
  have h1 : (A.map σ).transpose * J = B := by
    have h := congrArg (fun x => x * B) hC
    rw [Matrix.mul_assoc, hAB, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

end CFSG
