module

public import CFSG.LocalAnalysis.StandardType.GGE6DepModelDefs
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType.E6Dep

public lemma reflMat_mulVec (α h u : Vec6) :
    (reflMat α h).mulVec u = u - (α ⬝ᵥ u) • h := by
  simp only [reflMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep

public lemma bil6_smul_left (a : ZMod 3) (u w : Vec6) :
    bil6 (a • u) w = a * bil6 u w := by
  simp only [bil6, smul_dotProduct, smul_eq_mul]

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep

public lemma bil6_smul_right (b : ZMod 3) (u w : Vec6) :
    bil6 u (b • w) = b * bil6 u w := by
  simp only [bil6, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep

public lemma bil6_add_left (u₁ u₂ w : Vec6) :
    bil6 (u₁ + u₂) w = bil6 u₁ w + bil6 u₂ w := by
  simp only [bil6, add_dotProduct]

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep

public lemma isometry_bil6 {T : Mat6} (hiso : T.transpose * gram6 * T = gram6) (u w : Vec6) :
    bil6 (T.mulVec u) (T.mulVec w) = bil6 u w := by
  simp only [bil6]
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mul_assoc, hiso, ← Matrix.dotProduct_mulVec]

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep

public theorem gensL_isometry : ∀ i : Fin 6,
    (gensL i).transpose * gram6 * gensL i = gram6 := by
  decide +kernel

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep

public lemma reflNorm_mul : ∀ v : Vec6, norm6 v = 1 → reflNorm v * reflNorm v = 1 := by
  decide +kernel

end CFSG.StandardType.E6Dep
