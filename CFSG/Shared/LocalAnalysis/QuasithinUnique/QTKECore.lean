module

public import CFSG.LocalAnalysis.QuasithinUnique.QTKECore
import CFSG.LieType.BorelTits.Basic

namespace CFSG.Quasithin
open CFSG.QuasithinUnique (quasithinIsQTKECat)
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem pRank_le_two_of_pCoreOf_ne_bot (hK : quasithinIsQTKECat G)
    {H : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    CFSG.Open.pRank p H ≤ 2 := by
  have hloc : IsTwoLocal (Subgroup.normalizer (pCoreOf 2 H : Set G)) :=
    ⟨pCoreOf 2 H, hH, CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H, rfl⟩
  exact (CFSG.SectionRank.pRank_mono hp.one_lt
    (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H)).trans
      (pRank_le_two_of_isTwoLocal hK hloc hp hp2)

end CFSG.Quasithin
