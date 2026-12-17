module

public import CFSG.Yardstones.M19b85589cdfc.Definitions
public import CFSG.HardMathSupport.Cooperstein.AlternatingGeometry.E0Sub.Corner
public import CFSG.HardMathSupport.Cooperstein.Coordinator.TwE6.TBFinal
public import CFSG.HardMathSupport.Cooperstein.StructureLie.OrthMinusCent
public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.TightPairAndPureRank.Gls3PlusReeG2
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.GN516.GOrbProved
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.GN516.SymOverFinal
import CFSG.LieType.SeitzGeneration.OmegaF2.Plus
import CFSG.LieType.SeitzGeneration.OmegaF2.Minus
public import CFSG.Yardstones.M50b1bb4a7c08.SlotInputs
public import CFSG.CGT.PushingUpLit.SolKNA.QuatLieInspection
import CFSG.LieType.SeitzGeneration.ExcSeitzStatus
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.F4Phi3
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.E8Phi5
import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Final
public import CFSG.HardMathSupport.Seitz.G2Anisotropic.Coordinator.Cover
public import CFSG.LieType.SeitzGeneration.RootPairOrthMinusChar2
public import CFSG.LieType.SeitzGeneration.RootPairOrthPlusChar2
public import CFSG.LocalAnalysis.AGLEmbedding.SeitzCyc.ExcCyc

public section

namespace CFSG.Yardstones.M19b85589cdfc

theorem ys05_gls3PlusReeG2 :
    Gls3PlusReeG2 := by
  intro d m hd
  exact CFSG.AGLEmbeddingD2.McLaughlin.TightPairAndPureRank.gls3PlusCase_lie_reeG2 m d hd

theorem ys08_twistedE6TypeBound :
    TwistedE6TypeBound :=
  fun _ hf K _ _ _ hK σ hσ =>
    CFSG.HardMathSupport.Cooperstein.Coordinator.TwE6.twTypeBoundStmt_proved hf K hK σ hσ

theorem ys11_quaternionInspectionLie :
    CFSG.CGT.PushingUpLit.SolKNA.QuaternionInspectionLie :=
  CFSG.CGT.PushingUpLit.SolKNA.quaternionInspectionLie_of_cit3
    (CFSG.CGT.PushingUpLit.SolKNA.cit3Inductive_of_citInputs
      CFSG.Yardstones.M50b1bb4a7c08.citInputs_of_slots)
    (CFSG.CGT.PushingUpLit.SolKNA.tightLiftSimple_of_citInputs
      CFSG.Yardstones.M50b1bb4a7c08.citInputs_of_slots)

end CFSG.Yardstones.M19b85589cdfc
