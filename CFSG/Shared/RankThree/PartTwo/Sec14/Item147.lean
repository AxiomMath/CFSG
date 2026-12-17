module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.HallSubgroups.Core

namespace CFSG.RankThree.PartTwo.Sec14.Wales1411W
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem not_three_dvd_card_sup_two {N R : Subgroup G} (hRN : R ≤ Subgroup.normalizer (N : Set G))
    (hN3 : ¬ 3 ∣ Nat.card N) (hR2 : IsPGroup 2 R) : ¬ 3 ∣ Nat.card (N ⊔ R : Subgroup G) := by
  intro h3
  rw [sup_comm] at h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (h3.trans (card_sup_dvd_card_mul hRN)) with h | h
  · exact not_three_dvd_of_isPGroup_two hR2 h
  · exact hN3 h

end CFSG.RankThree.PartTwo.Sec14.Wales1411W
