module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Final
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.EscapingCaseOneEmbedding
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionDenominatorOrbit
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionInvariantNormalizer
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionNumeratorQuotientRoot

public section

namespace CFSG.ProperTwoGeneratedCore.Assembly

open CFSG.Open CFSG.BenderSuzuki CFSG.ShultStronglyClosedTI
open CFSG.BenderSuzuki.PFchapter1section1 CFSG.ProperTwoGeneratedCore.LocalCriterionNumerator
open CFSG.ProperTwoGeneratedCore.LocalCriterionInvariantNormalizer
open CFSG.ProperTwoGeneratedCore.LocalCriterionDenominator

variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {x : G}

namespace EscapingQuotientData

variable (hq : EscapingQuotientData H x) {J : Subgroup (EscapingQuotient x)}
  (hJ : CFSG.IsComponent J) (hxJ : escapingBar x ∉ J)
include hq hJ hxJ

theorem component_isSimpleBenderGroup : IsSimpleBenderGroup J :=
  CFSG.BenderSuzuki.theorem_SE_simple _ (hq.component_isStronglyEmbedded hJ hxJ)
    (hq.component_isSimpleGroup hJ hxJ)

theorem component_centralizer_normal :
    (Subgroup.centralizer (J : Set (EscapingQuotient x))).Normal := by
  have := hq.component_normal hJ hxJ
  infer_instance

end EscapingQuotientData

end CFSG.ProperTwoGeneratedCore.Assembly
