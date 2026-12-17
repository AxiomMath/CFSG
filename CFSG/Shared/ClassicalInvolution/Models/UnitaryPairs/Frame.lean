module

public import CFSG.ClassicalInvolution.Models.UnitaryPairs.Frame
import CFSG.Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CFSG.ClassicalInvolution.RouteD.SCRSu4
open Matrix
open CFSG.ClassicalInvolution.Phan
open CFSG.ClassicalInvolution.Models
open CFSG.LieType.Universal.Unitary
open CFSG.ClassicalGroups.Unitary
open CFSG.LieType.BorelTits
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

public theorem exists_unit_eigvec (hσ : IsUnitaryInvolution (unitaryInvolution K p f)) (h2 : (2 : K) ≠ 0)
    {ι : K} (hι : ι * ι = -1) (hσι : unitaryInvolution K p f ι = -ι) (B : Su K p f 2)
    (hB : suMat B * suMat B = -1) :
    ∃ v : Fin 2 → K, suMat B *ᵥ v = ι • v ∧
      unitaryInvolution K p f (v 0) * v 0 + unitaryInvolution K p f (v 1) * v 1 = 1 := by
  set σ := unitaryInvolution K p f with hσdef
  set Bm := suMat B with hBm
  have hB' : conjTr σ Bm = -Bm := conjTr_eq_neg_of_sq B hB
  have hdet : Bm.det = 1 := B.2.1
  have htr : Bm 0 0 + Bm 1 1 = 0 := trace_zero_of_sq h2 Bm hB hdet
  have hBe : ∀ i j, σ (Bm j i) = -Bm i j := by
    intro i j
    have := congrFun (congrFun hB' i) j
    simpa [conjTr] using this
  set P : Matrix (Fin 2) (Fin 2) K := (2 : K)⁻¹ • (1 - ι • Bm) with hP
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  have hPe : ∀ i j, P i j = (2 : K)⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) K) i j - ι * Bm i j) := by
    intro i j
    simp [hP]
  have hselfadj : ∀ i j, σ (P j i) = P i j := by
    intro i j
    rw [hPe, hPe, map_mul, hσ2, map_sub, map_mul, hσι, hBe]
    have : σ ((1 : Matrix (Fin 2) (Fin 2) K) j i) = (1 : Matrix (Fin 2) (Fin 2) K) i j := by
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
    rw [this]
    ring
  have hNN : (ι • Bm) * (ι • Bm) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB, hι]
    simp
  have hBP : Bm * P = ι • P := by
    have h1 : Bm * (1 - ι • Bm) = ι • (1 - ι • Bm) := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hB, smul_sub, smul_smul, hι]
      module
    simp only [hP, Matrix.mul_smul, h1, smul_comm ι (2 : K)⁻¹]
  have hPP : P * P = P := by
    have h1 : (1 - ι • Bm) * (1 - ι • Bm) = (2 : K) • (1 - ι • Bm) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hNN]
      module
    simp only [hP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
    have : (2 : K)⁻¹ * ((2 : K)⁻¹ * 2) = (2 : K)⁻¹ := by field_simp
    rw [this]
  have h22 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have hPtr : P 0 0 + P 1 1 = 1 := by
    rw [hPe, hPe]
    simp only [Matrix.one_apply_eq]
    linear_combination h22 + (-(2 : K)⁻¹ * ι) * htr
  have hex : ∃ j, P j j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hPtr
    rw [hcon 0, hcon 1] at this
    simp at this
  obtain ⟨j, hj⟩ := hex
  set w : Fin 2 → K := fun i => P i j with hwdef
  have hBw : Bm *ᵥ w = ι • w := by
    ext i
    have := congrFun (congrFun hBP i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w] using this
  have hww : σ (w 0) * w 0 + σ (w 1) * w 1 = P j j := by
    have := congrFun (congrFun hPP j) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
    simp only [hwdef]
    rw [hselfadj j 0, hselfadj j 1]
    exact this
  obtain ⟨μ, hμ⟩ := hσ.norm_surj (P j j)⁻¹ (by rw [map_inv₀, hselfadj j j]) (inv_ne_zero hj)
  refine ⟨μ • w, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hBw, smul_comm]
  · simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    calc σ μ * σ (w 0) * (μ * w 0) + σ μ * σ (w 1) * (μ * w 1) =
        σ μ * μ * (σ (w 0) * w 0 + σ (w 1) * w 1) := by ring
      _ = 1 := by rw [hμ, hww]; field_simp

end CFSG.ClassicalInvolution.RouteD.SCRSu4
