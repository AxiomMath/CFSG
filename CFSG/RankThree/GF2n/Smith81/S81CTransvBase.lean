module

public import CFSG.RankThree.GF2n.Smith81.Sec216LocalE3
import CFSG.Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace CFSG.RankThree.GF2n.Smith81.S81C

open Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem isTransvectionMat_of_vecMulVec {u φ : Fin n → K} (hu : u ≠ 0) (hφ : φ ≠ 0)
    (huφ : φ ⬝ᵥ u = 0) {k : GL (Fin n) K}
    (hk : (k : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec u φ) : IsTransvectionMat k := by
  have hsub : (k : Matrix (Fin n) (Fin n) K) - 1 = vecMulVec u φ := by
    rw [hk, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hsub, vecMulVec_mul_vecMulVec, huφ, zero_smul]
    simp
  · rw [hsub]
    exact sp_rank_vecMulVec_eq_one hu hφ

end CFSG.RankThree.GF2n.Smith81.S81C
