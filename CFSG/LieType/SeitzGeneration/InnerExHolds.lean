module

public import CFSG.HardMathSupport.Malle.SeitzCube.InnerExFrontier
public import CFSG.LieType.SeitzGeneration.ExcSeitzStatus
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.F4Phi3
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.E8Phi5
import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Final
import CFSG.Shared.LieType.SeitzGeneration.ExcSeitzStatus

public section

namespace CFSG.LieType.SeitzGeneration

section Anisotropic


end Anisotropic

section InnerEx


theorem kFactSeitzRankTwoInnerEx_holds : KFactSeitzRankTwoInnerEx :=
  CFSG.HardMathSupport.Malle.SeitzCube.kFactSeitzRankTwoInnerEx_of_anisoN
    seitzExcAnisotropicNotG2ThreePlus_holds

end InnerEx

end CFSG.LieType.SeitzGeneration
