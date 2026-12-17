module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328.Leaves
import CFSG.Adapters.StatedClassicalSmallOrders
import CFSG.Adapters.StatedClassicalUnitaryOrders

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r3s_pos_card {K : Type} [Group K] [Finite K] {Z X : Subgroup K}
    (h : Pos K Z X) : Nat.card X = 60480 ∨ Nat.card X = 16547328 := by
  obtain ⟨-, -, -, -, -, hcen, hlie⟩ := h
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center ↥X)
  rw [hcen] at hmul
  rcases hlie with hl | hl
  · left
    rw [hmul, hl.card_psl_three_four]
  · right
    rw [hmul, CFSG.Open.StatedAPI.card_of_statedClassicalModel_psu_three_eight
      (hl.statedClassicalModel (by decide))]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
