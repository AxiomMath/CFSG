module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.SubgroupRank

namespace CFSG.LargeEvenClassification.Helpers
universe groupUniverse
open CFSG.Open

public theorem pRank_le_card {Ambient : Type groupUniverse} [Group Ambient] [Finite Ambient]
    {prime : ℕ} (hprime : 1 < prime) (Local : Subgroup Ambient) :
    pRank prime Local ≤ Nat.card Ambient := CFSG.SectionRank.pRank_le_card_of_one_lt hprime Local

end CFSG.LargeEvenClassification.Helpers

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_pRank_eq_top_of_mulEquiv {W : Type} [CommGroup W] [Finite W]
    {L : Subgroup (MulAut W)} {X : Type} [Group X] [Finite X] (e : ↥L ≃* X) :
    CFSG.Open.pRank 3 L = CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
  (CFSG.SectionRank.pRank_eq_pRank_top_subgroup (p := 3) L).trans
    (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
