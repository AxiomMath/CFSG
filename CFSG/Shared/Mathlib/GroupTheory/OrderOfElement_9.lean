module

public import Mathlib.GroupTheory.OrderOfElement
import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.CtxCommute
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem mem_sup_zpowers_cases {t u x : G} (ht : orderOf t = 2) (hu : orderOf u = 2)
    (hut : u * t = t * u) (hx : x ∈ Subgroup.zpowers u ⊔ Subgroup.zpowers t) :
    x = 1 ∨ x = u ∨ x = t ∨ x = t * u := by
  have hcomm : ∀ a ∈ Subgroup.zpowers u, ∀ b ∈ Subgroup.zpowers t, a * b = b * a := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ((Commute.zpow_left (show Commute u t from hut) i).zpow_right j).eq
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    (CFSG.OddStandard.SmallF3.HarrisU33.mem_sup_iff_of_commute hcomm).mp hx
  rcases sft_zpowers_cases hu ha with rfl | rfl <;>
    rcases sft_zpowers_cases ht hb with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (Or.inl (by simp)))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (Or.inr hut))

end CFSG.OddStandard.SmallF3.Omega
