module

public import CFSG.RankThree.PartOne.S12.InputsCT
public import CFSG.RankThree.PartTwo.Sec21.Item22Sec7

namespace CFSG.RankThree.PartTwo.Sec21
open scoped MatrixGroups
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.IsChainSystem.ctTorusCondition [Finite G] {r : ℕ} {E : Subgroup G} {K : Fin r → Subgroup G}
    (h : IsChainSystem r E K) : PartOne.CTTorusCondition 3 E K := by
  have key : ∀ (H : Subgroup G) (c : ℕ), H ≤ E → Nat.card E = c * Nat.card H →
      H.relIndex E = c := by
    intro H c hHE hc
    have h1 := Subgroup.relIndex_mul_card H E
    rw [inf_eq_left.mpr hHE, hc] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  refine ⟨fun i => ⟨h.split i, key _ 3 inf_le_left (h.index i)⟩, fun i j hij => ?_⟩
  exact key _ (3 ^ 2) inf_le_left (by rw [h.index₂ i j hij]; norm_num)

end CFSG.RankThree.PartTwo.Sec21
