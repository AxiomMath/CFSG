module

public import Mathlib.GroupTheory.OrderOfElement
import CFSG.Foundations.KCore
import CFSG.GroupTheory.PCore.Construction

namespace CFSG.RankThree.PartTwo.Sec20.Res7
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_sup_zpowers [Finite G] (Y : Subgroup G) {y : G} (hy : orderOf y = 3) (hyY : y ∉ Y)
    (hcomm : ∀ z ∈ Y, z * y = y * z) :
    Nat.card (Y ⊔ Subgroup.zpowers y : Subgroup G) = Nat.card Y * 3 := by
  have hYN : Y ≤ Subgroup.normalizer (Subgroup.zpowers y : Set G) := fun z hz =>
    LocalAnalysis.UniquenessCase.UC22.R847O3.mem_normalizer_zpowers_of_mul_comm (hcomm z hz)
  have h1 := Quasithin.H13.L32A.TJ1.card_sup_mul_card_inf hYN
  have hinf : Y ⊓ Subgroup.zpowers y = ⊥ := by
    have hdvd : Nat.card (Y ⊓ Subgroup.zpowers y : Subgroup G) ∣ 3 := by
      rw [← hy, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact Subgroup.card_eq_one.mp h
    · exfalso
      have heq : Y ⊓ Subgroup.zpowers y = Subgroup.zpowers y :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, Nat.card_zpowers, hy])
      have hy' : y ∈ Y ⊓ Subgroup.zpowers y := by
        rw [heq]
        exact Subgroup.mem_zpowers y
      exact hyY hy'.1
  rw [hinf, Subgroup.card_bot, mul_one, Nat.card_zpowers, hy] at h1
  exact h1

end CFSG.RankThree.PartTwo.Sec20.Res7
