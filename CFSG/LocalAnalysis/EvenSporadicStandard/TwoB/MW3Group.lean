module

public import Mathlib.GroupTheory.Index

public section

namespace CFSG.EvenSporadicStandard.TwoB.MW3

theorem eq_of_le_of_natCard_le {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    (hK : Nat.card K ≠ 0) (hcard : Nat.card K ≤ Nat.card H) : H = K := by
  have : Finite K := Nat.finite_of_card_ne_zero hK
  exact Subgroup.eq_of_le_of_card_ge hle hcard

end CFSG.EvenSporadicStandard.TwoB.MW3
