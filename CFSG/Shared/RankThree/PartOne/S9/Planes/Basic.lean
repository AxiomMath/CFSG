module

public import Mathlib.GroupTheory.OrderOfElement
import CFSG.RankThree.PartOne.S9.Planes.Basic

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott.InnerFusion
open Subgroup
variable {G : Type} [Group G]

public theorem card_sup_zpowers_eq_nine [Finite G] {a b : G} (ha : orderOf a = 3) (hb : b ^ 3 = 1)
    (hba : b ∉ zpowers a) (hab : a * b = b * a) : Nat.card ↥(zpowers a ⊔ zpowers b) = 9 := by
  rw [CFSG.RankThree.PartOne.Planes.card_sup_zpowers Nat.prime_three (zpowers a) hb hba
    (fun u hu => ?_), Nat.card_zpowers, ha]
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
  exact ((show Commute a b from hab).zpow_left i).eq

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott.InnerFusion
