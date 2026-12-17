module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.Adapters.LieModelOrders
import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.BlockFactsThreeDvd

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open CFSG.Blueprint

public theorem three_dvd_card_of_isL2 {X : Type} [Group X] {n : ℕ} (h : IsL2 X n) :
    3 ∣ Nat.card X := by
  rw [show Nat.card X = ordA 1 (2 ^ n) from by
    simpa [CFSG.EvenSmallLie.CatalogOrders.lieOrd] using h.card_eq_lieOrd (by norm_num)]
  exact CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.three_dvd_ordA (k := 1) (by norm_num)

end CFSG.LocalAnalysis.UniquenessCase.UC22
