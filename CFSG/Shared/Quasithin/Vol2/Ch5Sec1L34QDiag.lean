module

public import CFSG.Blueprint.Catalog
import CFSG.GH74.Orders.LieType
import CFSG.Quasithin.Vol2.Ch5Sec1L34QDiag

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Blueprint (LieModel)

public theorem pow_three_dvd_card_of_lieModel_PSU {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {L : Type} [Group L] (h : LieModel L .PSU 3 p m) : p ^ 3 ∣ Nat.card L := by
  rw [CFSG.GH74.card_of_lieModel_PSU (n := 3) (by norm_num) hp2 h]
  exact (pow_dvd_pow_of_dvd (dvd_pow_self p (by have := h.admissible.2.1; omega)) 3).trans
    (pow_three_dvd_ordTwistedA_two (Nat.one_le_pow _ _ hp.pos))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
