module

public import CFSG.Yardstones.Mfa62e01cc6fa.Definitions
public import CFSG.LocalAnalysis.ComponentClassification.GS79bSec5.CanonicalRoute
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB82KStatements
import CFSG.LocalAnalysis.ComponentClassification.GSThmB82A10TFinal
import CFSG.LocalAnalysis.ComponentClassification.Foote1978.FooteTypeMaximalRoute

public section

namespace CFSG.Yardstones.Mfa62e01cc6fa

open CFSG.ComponentClassification

theorem ys01_solomon75LocalStructure :
    OddStandard.Solomon75.Solomon75LocalStructure :=
  CFSG.OddStandard.Solomon75.localStructure_of_solomon2AnInput
    (CFSG.OddStandard.Solomon75.solomon2AnInput_of_gh74Milestone
      @CFSG.Milestones.cl_lit_gh74_sectional_two_rank_four_models)

theorem ys03_swapMemberResidueNineExact :
    SolMax.SwapP2.SwapMemberResidueNineExact :=
  CFSG.ComponentClassification.SolMax.SwapP2.ys06_of_exactGenerationInput
    CFSG.ComponentClassification.SolMax.SwapP2.exactGenerationInput_holds

theorem ys09_footeMaximalUnbalancedInput :
    FooteLit.FooteMaximalUnbalancedInput :=
  CFSG.ComponentClassification.FooteLit.footeMaximalUnbalancedInput_of_rankIncrease
    CFSG.ComponentClassification.FooteLit.footeRankIncrease_holds

theorem ys08_griessSolomonInput
    : GSLit.GriessSolomonInput := by
  exact CFSG.ComponentClassification.GS79bSec5.griessSolomonInput_of_canonicalRoute
    ys09_footeMaximalUnbalancedInput



theorem ys13_lemma39TwoDiscK2Hub :
    Lemma39TwoDiscK2Hub :=
  Sol76.Sig.GSYard03.lemma39TwoDiscK2At_solRestrictedHub_holds

end CFSG.Yardstones.Mfa62e01cc6fa
