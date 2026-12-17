module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporKit
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartTwo.Sec4.Item434SporE81

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.LocalCores
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open Item434Kit Item434Alt Item434Spor

variable {G : Type} [Group G] [Finite G] {A M Q : Subgroup G} {X : Type*} [Group X]

theorem false_of_e27 {W : Type*} [Group W] {J : Subgroup W} [Finite J] (h : Ctx434Core G A M Q)
    (e : layer G ⧸ Subgroup.center (layer G) ≃* J) (hcen : Subgroup.center J = ⊥)
    (hout : ¬ 3 ∣ Nat.card (Outer J))
    (hE : ∀ P : Subgroup J, CFSG.Assembly.IsElemAbelian 3 P → Nat.card P = 27 →
      ∃ B E : Subgroup J, B ≤ P ∧ 9 ≤ Nat.card B ∧ CFSG.Assembly.IsElemAbelian 3 E ∧
        81 ≤ Nat.card E ∧ ∀ b ∈ B, ∀ d ∈ E, b * d = d * b)
    (hZ : Subgroup.center (layer G) = ⊥) (h27 : Nat.card h.layerStar = 27) : False := by
  have h27' : Nat.card (A.map (quotConj e)) = 27 := by rw [Item434Cover.card_map_quotConj_eq h e]; exact h27
  set P := (A.map (quotConj e)).comap (MulAut.conj : J →* MulAut J) with hPdef
  have hPmap : P.map MulAut.conj = A.map (quotConj e) := map_comap_conj_eq h e hout
  have hinj := conj_injective_of_center_bot hcen
  have hP27 : Nat.card P = 27 := by
    rw [← Subgroup.card_map_of_injective hinj, hPmap, h27']
  have hPe : CFSG.Assembly.IsElemAbelian 3 P :=
    HardMathSupport.Dickson.I271.isElemAbelian_of_map_injective' hinj (hPmap ▸ isElemAbelian_map_quotConj h e)
  obtain ⟨B, E, hBP, hB9, hEe, hE81, hBE⟩ := hE P hPe hP27
  exact false_of_e81 h hZ e hcen hPmap hBP hB9 hEe hE81 hBE

end CFSG.RankThree.PartTwo.Sec4.Item434SporE81
