module

public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.SectionRank.GroupRankTransport

namespace CFSG.ComponentClassification.UnbalancedLayer

public theorem pRank_eq_of_mulEquiv {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y] {p : ℕ}
    (_hp : 1 < p) (e : X ≃* Y) : pRank p X = pRank p Y := CFSG.pRank_congr_of_mulEquiv e p

end CFSG.ComponentClassification.UnbalancedLayer
