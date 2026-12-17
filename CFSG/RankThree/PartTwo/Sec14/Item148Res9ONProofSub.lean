module

public import CFSG.RankThree.PartTwo.Sec4.Vocabulary
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.RankThree.PartTwo.Sec14

namespace Res9ON

theorem card_of_isTripleCover_a7 {X : Type*} [Group X]
    (h : Sec4.IsTripleCover X (alternatingGroup (Fin 7))) : Nat.card X = 7560 := by
  obtain ⟨h3, ⟨ψ⟩⟩ := h
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X)
  rw [Nat.card_congr ψ.toEquiv, card_alt7, h3] at hc
  omega

end Res9ON

end CFSG.RankThree.PartTwo.Sec14
