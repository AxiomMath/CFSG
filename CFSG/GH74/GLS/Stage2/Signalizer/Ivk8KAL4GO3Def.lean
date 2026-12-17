module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBLinearHigherBIsometry
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherRigidity
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

open Matrix CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification.CatalogueBLinearHigherB

@[expose] def KAL4Split {F : Type} [Field F] (A : GL (Fin 4) F) : Prop :=
  ∃ S : Submodule F (Fin 4 → F), Module.finrank F ↥S = 2 ∧
    ∀ x ∈ S, matrixQuadraticForm (A⁻¹ : GL (Fin 4) F) x = 0

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
