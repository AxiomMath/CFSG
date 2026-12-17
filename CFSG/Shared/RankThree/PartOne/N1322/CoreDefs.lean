module

public import CFSG.RankThree.PartOne.N1322.CoreDefs
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace CFSG.RankThree.PartOne.N1322
open scoped Matrix
variable {K : Type*} [Field K]

public theorem IsRefl.det_eq {g : GL (Fin 3) K} (hg : IsRefl g) :
    (g : Matrix (Fin 3) (Fin 3) K).det = -1 := by
  obtain ⟨r, φ, hr, hφ, hgm⟩ := hg
  have h1 : (g : Matrix (Fin 3) (Fin 3) K) =
      1 + Matrix.replicateCol Unit r * Matrix.replicateRow Unit (-φ) := by
    rw [hgm, ← Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_neg, sub_eq_add_neg]
  rw [h1, Matrix.det_one_add_replicateCol_mul_replicateRow, neg_dotProduct, hφ]
  ring

end CFSG.RankThree.PartOne.N1322
