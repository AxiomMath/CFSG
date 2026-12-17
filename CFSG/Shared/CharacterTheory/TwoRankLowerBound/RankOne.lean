module

public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.CharacterTheory.TwoRankLowerBound.RankOne
import CFSG.LocalAnalysis.RankThreeEvenClassification.RankTransport
import CFSG.RankThree.Classical.EvenSurvivingScalarRank

namespace CFSG.RankThree.CentralLift
open CFSG.Assembly.RankThreeEven (localRank)
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem localRank_le_of_mulEquiv [Finite G] [Finite H] (e : G ≃* H) {p : ℕ} (hp : p.Prime) :
    localRank p G ≤ localRank p H := by
  apply csSup_le'
  rintro _ ⟨K, hK, rfl⟩
  calc CFSG.Assembly.pRank p K ≤ CFSG.Assembly.pRank p (K.map e.toMonoidHom) :=
        CFSG.RankThreeEvenClassification.Helpers.pRank_le_map_of_injective p hp e.toMonoidHom
          e.injective K
    _ ≤ localRank p H :=
        CFSG.RankThree.Classical.pRank_le_localRank hp.one_lt (PartTwo.Sec15.Liebeck155R1L2.res1L2B_isTwoLocal_map_mulEquiv hK e)

end CFSG.RankThree.CentralLift
