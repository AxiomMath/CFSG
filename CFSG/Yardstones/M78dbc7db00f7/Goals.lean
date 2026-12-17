module

public import CFSG.LocalAnalysis.ComponentClassification.GS79bSec5.CanonicalRoute
public import CFSG.LocalAnalysis.ComponentClassification.Foote1978.FooteTypeMaximalRoute

public section

namespace CFSG.Yardstones.M78dbc7db00f7

open CFSG.ComponentClassification

theorem ys01_lemma39TwoDiscK2Hub :
    Lemma39TwoDiscK2Hub :=
  Sol76.Sig.GSYard03.lemma39TwoDiscK2At_solRestrictedHub_holds

theorem ys06_swapMemberResidueNineExact :
    SolMax.SwapP2.SwapMemberResidueNineExact :=
  CFSG.ComponentClassification.SolMax.SwapP2.ys06_of_exactGenerationInput
    CFSG.ComponentClassification.SolMax.SwapP2.exactGenerationInput_holds

theorem ys12_griessSolomonInput
    : GSLit.GriessSolomonInput :=
  CFSG.ComponentClassification.GS79bSec5.griessSolomonInput_of_canonicalRoute
    (CFSG.ComponentClassification.FooteLit.footeMaximalUnbalancedInput_of_rankIncrease
      CFSG.ComponentClassification.FooteLit.footeRankIncrease_holds)

end CFSG.Yardstones.M78dbc7db00f7
