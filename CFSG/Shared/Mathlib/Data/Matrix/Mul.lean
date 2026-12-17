module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace CFSG.StandardType.ClassicalPosition

public lemma fepome_conj_forward {K : Type} [Field K] {m : ℕ} (σ : K →+* K)
    (J : Matrix (Fin m) (Fin m) K) (A B X : Matrix (Fin m) (Fin m) K)
    (hAB : A * B = 1) (hC : (A.map σ).transpose * J * A = 1)
    (hX : (X.map σ).transpose * X = 1) :
    ((A * X * B).map σ).transpose * J * (A * X * B) = J := by
  obtain ⟨hJ, hB⟩ := fepome_conj_J_relation σ J A B hAB hC
  have hT := fepome_conj_transpose_expansion σ A X B
  rw [hT]
  calc (B.map σ).transpose * (X.map σ).transpose * (A.map σ).transpose * J * (A * X * B)
      = (B.map σ).transpose * (X.map σ).transpose * ((A.map σ).transpose * J * A) * X * B := by
        noncomm_ring
    _ = (B.map σ).transpose * (X.map σ).transpose * 1 * X * B := by rw [hC]
    _ = (B.map σ).transpose * (X.map σ).transpose * X * B := by rw [Matrix.mul_one]
    _ = (B.map σ).transpose * ((X.map σ).transpose * X) * B := by noncomm_ring
    _ = (B.map σ).transpose * 1 * B := by rw [hX]
    _ = (B.map σ).transpose * B := by rw [Matrix.mul_one]
    _ = (A.map σ).transpose⁻¹ * B := by rw [hB]
    _ = J := hJ.symm

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public lemma fepome_conj_reverse {K : Type} [Field K] {m : ℕ} (σ : K →+* K)
    (J : Matrix (Fin m) (Fin m) K) (A B X : Matrix (Fin m) (Fin m) K)
    (hAB : A * B = 1) (hC : (A.map σ).transpose * J * A = 1)
    (hY : ((A * X * B).map σ).transpose * J * (A * X * B) = J) :
    (X.map σ).transpose * X = 1 := by
  have hABσ : (A.map σ) * (B.map σ) = 1 := by
    rw [← Matrix.map_mul, hAB]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hunitAT : IsUnit ((A.map σ).transpose).det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse hABσ
  have hunitA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAB
  have hBA : B * A = 1 := by
    have h : B = A⁻¹ := (Matrix.inv_eq_right_inv hAB).symm
    rw [h, Matrix.nonsing_inv_mul _ hunitA]
  obtain ⟨hJ, hB⟩ := fepome_conj_J_relation σ J A B hAB hC
  have hY2 : (B.map σ).transpose * ((X.map σ).transpose * X) * B = J := by
    have h0 := hY
    rw [fepome_conj_transpose_expansion σ A X B] at h0
    have hr : (B.map σ).transpose * (X.map σ).transpose * (A.map σ).transpose * J *
          (A * X * B)
        = (B.map σ).transpose * ((X.map σ).transpose * X) * B := by
      calc (B.map σ).transpose * (X.map σ).transpose * (A.map σ).transpose * J *
            (A * X * B)
          = (B.map σ).transpose * (X.map σ).transpose *
              ((A.map σ).transpose * J * A) * X * B := by noncomm_ring
        _ = (B.map σ).transpose * (X.map σ).transpose * 1 * X * B := by rw [hC]
        _ = (B.map σ).transpose * (X.map σ).transpose * X * B := by rw [Matrix.mul_one]
        _ = (B.map σ).transpose * ((X.map σ).transpose * X) * B := by noncomm_ring
    rw [hr] at h0
    exact h0
  have hY3 : (A.map σ).transpose⁻¹ * ((X.map σ).transpose * X) * B =
      (A.map σ).transpose⁻¹ * B := by
    rw [hB, hJ] at hY2
    exact hY2
  have h1 : (A.map σ).transpose⁻¹ * ((X.map σ).transpose * X) =
      (A.map σ).transpose⁻¹ := by
    calc (A.map σ).transpose⁻¹ * ((X.map σ).transpose * X)
        = (A.map σ).transpose⁻¹ * ((X.map σ).transpose * X) * (B * A) := by
          rw [hBA, Matrix.mul_one]
      _ = ((A.map σ).transpose⁻¹ * ((X.map σ).transpose * X) * B) * A := by
          noncomm_ring
      _ = ((A.map σ).transpose⁻¹ * B) * A := by rw [hY3]
      _ = (A.map σ).transpose⁻¹ * (B * A) := by noncomm_ring
      _ = (A.map σ).transpose⁻¹ := by rw [hBA, Matrix.mul_one]
  have h2 : (X.map σ).transpose * X = 1 := by
    have h := congrArg (fun M => (A.map σ).transpose * M) h1
    rw [← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv ((A.map σ).transpose) hunitAT] at h
    simpa only [Matrix.one_mul] using h
  exact h2

end CFSG.StandardType.ClassicalPosition
