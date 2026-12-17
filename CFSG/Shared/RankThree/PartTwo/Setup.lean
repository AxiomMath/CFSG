module

public import CFSG.RankThree.PartTwo.Setup
import CFSG.LocalAnalysis.SectionRank.KGroupSectionClosure

namespace CFSG.RankThree.PartTwo.Sec4.Census

public theorem sectionFourHyp_subgroup {G : Type} [Group G] [Finite G] (hG : SectionFourHyp G)
    (H : Subgroup G) : SectionFourHyp H :=
  ⟨CFSG.SectionRank.K_group_section_closure_inCatalog hG.kGroup H ⊥ QuotientGroup.quotientBot,
    (PartOne.Sec9A.evenRank_subgroup_le H).trans hG.evenRank_le,
    fun p hp h3 => (localRank_subgroup_le hp H).trans_lt (hG.localRank_lt p hp h3)⟩

end CFSG.RankThree.PartTwo.Sec4.Census
