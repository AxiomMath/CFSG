module

public import CFSG.LieType.Chevalley.WeylRoots
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.RankThree.PartOne.K133H.G2Plane

namespace CFSG.LocalAnalysis.GLTheoremA.T171Sh
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem not_dvd_card_weylGroup_G2 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ p ∣ Nat.card (WeylGroup Tag.G2) := by
  rw [RankThree.PartOne.K133H.card_weylGroup_G2]
  exact not_dvd_twelve_of_five_le hp h5

end CFSG.LocalAnalysis.GLTheoremA.T171Sh
