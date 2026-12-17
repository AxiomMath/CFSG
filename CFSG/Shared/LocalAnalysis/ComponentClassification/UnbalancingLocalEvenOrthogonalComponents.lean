module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinates
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataQuotient
import CFSG.Assembly.GL83LieDefs
import CFSG.LocalAnalysis.ComponentClassification.UnbalancingLocalEvenOrthogonalComponents
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalModelOuterTwoPart

namespace CFSG.SeitzReduction.OmegaPilot
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear (matrixProjectiveDerived)
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.UnbalancingLocal.EvenOrthogonalComponents (conj_injective_matrixProjectiveDerived)
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter (exists_outer_two_part_le)
variable {K : Type} [Field K] [Finite K]

public theorem statedClassicalModel_coordinatePlus {n f : ℕ} (hf : 1 ≤ f) (hK : Nat.card K = 2 ^ f)
    (hn : 4 ≤ n) :
    StatedClassicalModel (matrixProjectiveDerived (coordinateQuadPlus n K)) .POmegaPlus n 2 f :=
  ⟨⟨Nat.prime_two, hf, hn⟩, K, inferInstance, inferInstance, hK,
    ⟨(coordinatePlusWitnessEquiv K (MulEquiv.refl _)).symm⟩⟩

end CFSG.SeitzReduction.OmegaPilot
