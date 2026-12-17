module

public import CFSG.RankThree.PartTwo.Sec3.Item321
import CFSG.LieType.BorelTits.Basic

namespace CFSG.RankThree.PartTwo.Sec20.Res4
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem le_normalizer_omegaZOf_of_le_normalizer {X Y : Subgroup G}
    (h : Y ≤ Subgroup.normalizer (X : Set G)) :
    Y ≤ Subgroup.normalizer (Sec3.omegaZOf (CFSG.Open.pCoreOf 2 X) : Set G) := by
  have : (CFSG.omegaOneCenter (⊤ : Subgroup ↥(CFSG.Open.pCoreOf 2 X))).Characteristic :=
    Sec18.Item181ThreeProof.omegaOneCenter_top_characteristic
  exact (h.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 X)).trans
    (Holt.General.NoRelevant.normalizer_le_normalizer_map _)

end CFSG.RankThree.PartTwo.Sec20.Res4
