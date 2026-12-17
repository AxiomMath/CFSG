module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.ComponentClassification.TwoRankSylow
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CoprimeQuotientRank

namespace CFSG.ProperTwoGeneratedCore
open CFSG.Open
open CFSG.RankThreeCoreUniqueness.Helpers
universe u
variable {G : Type u} [Group G] [Finite G]

public theorem sylow_two_rank_eq (S : Sylow 2 G) :
    pRank 2 (S : Subgroup G) = twoRank G := by
  rw [pRank_subgroup_eq_internal_top 2 (by decide)]
  exact CFSG.ComponentClassification.TwoRankSylow.invariant S

end CFSG.ProperTwoGeneratedCore
