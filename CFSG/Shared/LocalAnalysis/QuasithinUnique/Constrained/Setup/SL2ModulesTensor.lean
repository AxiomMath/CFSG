module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesTensor

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc
open CFSG.LieType.Chevalley
open CFSG.QuasithinUnique.Setup.SL2Modules
open scoped MatrixGroups
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem lElt_eq (c : K) : (lElt c : SL(2, K)) = WSL * uElt (-c) * WSL⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp [lElt, uElt, WSL]

end CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc
