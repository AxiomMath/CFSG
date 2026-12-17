module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs

open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

theorem card_eq_of_isAlt6_quot {K : Type} [Group K] (hA : IsAlt (K ⧸ center K) 6) :
    Nat.card K = 360 * Nat.card (center K) := by
  obtain ⟨eA⟩ := hA
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (center K)
  have hA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    rfl
  rw [Nat.card_congr eA.toEquiv, hA6] at h1
  exact h1

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs
