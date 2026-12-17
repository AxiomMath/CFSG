module

public import CFSG.RankThree.PartTwo.Sec4.Item41Narrow
import CFSG.RankThree.GroupTheory.ThetaQuotientTransport
import CFSG.RankThree.PartTwo.Sec4.Census.Transfer
import CFSG.RankThree.PartTwo.Sec4.Item422Proof

namespace CFSG.RankThree.PartTwo.Sec4
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open Item422Proof

public theorem Item41Narrow.sectionFourHyp_component (h1 : Item4_1LargePrime) {G : Type} [Group G]
    [Finite G] (hS4 : SectionFourHyp G) {K : Subgroup (G ⧸ aschbacherSolvableCore 3 G)}
    (hK : IsComponent K) : SectionFourHyp K := by
  set e := comapQuotientEquiv (aschbacherSolvableCore 3 G) K
  have hq := CFSG.LocalCores.isQuasisimple_of_mulEquiv e.symm hK.1
  exact Census.sectionFourHyp_of_mulEquiv e (Item41Narrow.sectionFourHyp_section h1 hS4 _ _
    (fun h => three_not_dvd_card_aschbacherSolvableCore
      (h.trans (Item41Narrow.card_subgroupOf_dvd _ _))) hq)

end CFSG.RankThree.PartTwo.Sec4
