module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive.Invol.SpHeis

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher (formJ)
variable {r : ℕ} {K : Type} [Field K]

public theorem spT_smul_right (c : K) (a b : Fin r ⊕ Fin r → K) :
    spT b (c • a) = c • spT b a := by
  simp only [spT, Matrix.smul_vecMulVec]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
