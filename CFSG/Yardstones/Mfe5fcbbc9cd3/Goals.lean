module

public import CFSG.LocalAnalysis.ComponentClassification.GS79bSec5.CanonicalRoute
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB82KStatements
import CFSG.LocalAnalysis.ComponentClassification.GS82Step2L34Free
import CFSG.LocalAnalysis.ComponentClassification.Foote1978.FooteTypeMaximalRoute

public section

namespace CFSG.Yardstones.Mfe5fcbbc9cd3

open CFSG.ComponentClassification

theorem ys06_swapMemberResidueNineExact :
    SolMax.SwapP2.SwapMemberResidueNineExact :=
  CFSG.ComponentClassification.SolMax.SwapP2.ys06_of_exactGenerationInput
    CFSG.ComponentClassification.SolMax.SwapP2.exactGenerationInput_holds

theorem ys13_footeMaximalUnbalancedInput :
    FooteLit.FooteMaximalUnbalancedInput :=
  CFSG.ComponentClassification.FooteLit.footeMaximalUnbalancedInput_of_rankIncrease
    CFSG.ComponentClassification.FooteLit.footeRankIncrease_holds

theorem ys12_griessSolomonInput
    : GSLit.GriessSolomonInput := by
  exact CFSG.ComponentClassification.GS79bSec5.griessSolomonInput_of_canonicalRoute
    ys13_footeMaximalUnbalancedInput

end CFSG.Yardstones.Mfe5fcbbc9cd3
