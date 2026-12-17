module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.IsField

namespace CFSG.RankThree.PartTwo.Sec21.AS76.L44
open Matrix
variable {K : Type*} [Field K] {n : ℕ}

public theorem dotProduct_mulVec_comm {R : Matrix (Fin n) (Fin n) K} (hRs : Rᵀ = R) (u v : Fin n → K) :
    u ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ u) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hRs]

end CFSG.RankThree.PartTwo.Sec21.AS76.L44

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Matrix
variable {n : ℕ} {K : Type} [Field K]

public theorem vecMulVec_ne_zero {v φ : Fin n → K} (hv : v ≠ 0) (hφ : φ ≠ 0) :
    vecMulVec v φ ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hφ
  intro h
  have := congrFun (congrFun h i) j
  simp only [vecMulVec_apply] at this
  exact mul_ne_zero hi hj this

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG
open Matrix
variable {K : Type*} [Field K] {m : ℕ}

public theorem vecMulVec_mulVec_smul (c a v : Fin m → K) : vecMulVec c a *ᵥ v = (a ⬝ᵥ v) • c := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

end CFSG

namespace CFSG
open scoped IsMulCommutative Matrix
variable {F : Type*} [Field F] {n : ℕ}

public theorem transv_mulVec (u φ x : Fin n → F) :
    (1 + Matrix.vecMulVec u φ) *ᵥ x = x + (φ ⬝ᵥ x) • u := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

end CFSG

namespace CFSG.RankThree.PartOne.KCUnitaryRegular
open Matrix
variable {K : Type*} [Field K] {n : ℕ}

public theorem eq_zero_of_forall_mulVec_eq_zero {M : Matrix (Fin n) (Fin n) K}
    (hM : ∀ v, M *ᵥ v = 0) : M = 0 := by
  ext i j
  have h1 := congrFun (hM (Pi.single j 1)) i
  rwa [mulVec_single_one, col_apply] at h1

end CFSG.RankThree.PartOne.KCUnitaryRegular
