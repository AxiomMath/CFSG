module

public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.LocalAnalysis.RankThreeEvenClassification.LocalRank

namespace CFSG.RankThree.PartOne.Sec12Two
open CFSG
open CFSG.Assembly
open CFSG.Assembly.RankThreeEven
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

public theorem pRank_le_localRank_of_isTwoLocal {p : ℕ} (hp : p.Prime) {H : Subgroup G}
    (hH : IsTwoLocal H) : CFSG.Assembly.pRank p H ≤ localRank p G :=
  CFSG.RankThreeEvenClassification.Helpers.pRank_le_twoLocalRank p hp H hH

end CFSG.RankThree.PartOne.Sec12Two
