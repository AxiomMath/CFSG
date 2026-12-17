module

public import CFSG.RankThree.PartTwo.Sec11.Item116R1CensusPure
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.L28.OutThree.Main
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.SmallRank.OutThreeCore

public section

open CFSG CFSG.RankThree.PartTwo Subgroup

namespace CFSG.RankThree.PartTwo.Sec11

section Certified


theorem cyclicSylowThreeOutAbelian_holds
    : CyclicSylowThreeOutAbelian := by
  intro J _ _ hKG hsimple hnonab hcyc σ τ
  have := hsimple
  have hcat : CFSG.Open.IsCatalogGroup J :=
    CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.SmallRank.isCatalogGroup_of_isKGroup_simple hKG
  exact CFSG.LocalAnalysis.RankThreeTheoremC.L28.OutThree.outCommInner_of_catalog hsimple hnonab
    hcat (HardMathSupport.Timmesfeld.Tables.Census.pRank_three_le_one_of_sylow_cyclic hcyc) σ τ

end Certified

end CFSG.RankThree.PartTwo.Sec11
