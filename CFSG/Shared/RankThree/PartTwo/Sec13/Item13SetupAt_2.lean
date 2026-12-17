module

public import CFSG.RankThree.PartTwo.Sec4.Item41Narrow
import CFSG.RankThree.PartTwo.Sec13.Item13SetupAt
import CFSG.RankThree.PartTwo.Sec4.Census.Transfer

namespace CFSG.RankThree.PartTwo.Sec12.Hering129C
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

public theorem sectionFourHyp_quot (h1 : Sec4.Item4_1LargePrime) (hG : TheoremFourHyp G) {x : G}
    (hx1 : x ≠ 1) {Y : Subgroup G} (hY : Y ∈ thetaComponentsAt 3 x) :
    SectionFourHyp (Y ⧸ aschbacherSolvableCore 3 Y) := by
  obtain ⟨L', hL', rfl⟩ := hY
  have hS4 : SectionFourHyp (Subgroup.centralizer ({x} : Set G)) :=
    hG.sectionFourHyp (Sec17.Proof1711.centralizer_ne_top hG hx1)
  exact Sec4.Census.sectionFourHyp_of_mulEquiv
    (Sec13.thetaQuotEquivSub (Subgroup.centralizer ({x} : Set G)) L')
    (Sec4.Item41Narrow.sectionFourHyp_thetaQuotient h1 hS4 hL')

end CFSG.RankThree.PartTwo.Sec12.Hering129C
