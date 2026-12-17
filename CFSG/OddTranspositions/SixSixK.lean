module

public import CFSG.OddTranspositions.FaithfulBlocks

public section

namespace CFSG.OddTranspositions

open CFSG.Timmesfeld CFSG.Timmesfeld.Bridge CFSG.Timmesfeld.Bridge.Asc72
open CFSG.Timmesfeld.Connectivity

open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {D : Set G}

attribute [local instance] blockKernel_normal

omit [Finite G] in
theorem normal_odd_sup_odd {A B : Subgroup G} (hA : A.Normal) (_hB : B.Normal)
    (hAodd : Odd (Nat.card A)) (hBodd : Odd (Nat.card B)) :
    Odd (Nat.card (A ⊔ B : Subgroup G)) := by
  let := hA
  let := _hB
  have hindexOdd : Odd (A.relIndex (A ⊔ B)) := by
    rw [Subgroup.relIndex_sup_left]
    exact hBodd.of_dvd_nat (Subgroup.relIndex_dvd_card (H := A) (K := B))
  let within := A.subgroupOf (A ⊔ B)
  have hwithinCard : Nat.card within = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : A ≤ A ⊔ B)).toEquiv
  have hproduct := within.index_mul_card
  have hindex : within.index = A.relIndex (A ⊔ B) := rfl
  rw [hindex, hwithinCard] at hproduct
  rw [← hproduct]
  exact hindexOdd.mul hAodd

end CFSG.OddTranspositions
