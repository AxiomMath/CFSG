module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.Rank

namespace CFSG.StandardType.ClassicalPosition

public lemma brd_rank_formAdj {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    {G : Matrix ι ι F} (hG : IsUnit G.det) (M : Matrix ι ι F) :
    Matrix.rank (formAdj σ G M) = Matrix.rank M := by
  have hX : (G⁻¹ * Matrix.transpose (M.map σ)).rank = M.rank := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det G⁻¹ (Matrix.transpose (M.map σ))
      (Matrix.isUnit_nonsing_inv_det G hG), Matrix.rank_transpose, brd_rank_map_ringHom σ M]
  unfold formAdj
  rw [Matrix.rank_mul_eq_left_of_isUnit_det G (G⁻¹ * Matrix.transpose (M.map σ)) hG, hX]

end CFSG.StandardType.ClassicalPosition
