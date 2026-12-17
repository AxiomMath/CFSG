module

public import CFSG.Foundations.Basic

public section

namespace CFSG.RankThree.PartOne.MB3

open Subgroup
open scoped commutatorElement

variable {T : Type} [Group T]

theorem eq_of_isComponent {S E : Subgroup T} (hS : IsSimpleGroup ↥S)
    (hcomm : ∀ x y : T, ⁅x, y⁆ ∈ S) (hE : CFSG.IsComponent E) : E = S := by
  have hperf : ⁅E, E⁆ = E := Subgroup.isPerfect_iff.mp hE.1.1
  have hES : E ≤ S := by
    rw [← hperf, Subgroup.commutator_le]
    intro x _ y _
    exact hcomm x y
  rcases (hE.2.subgroupOf (K := S)).eq_bot_or_top_of_isSimpleGroup hS with h | h
  · exfalso
    apply Quasithin.S152V.ne_bot_of_quasisimple hE.1
    rw [eq_bot_iff]
    intro x hx
    have hxS : (⟨x, hES hx⟩ : S) ∈ E.subgroupOf S := hx
    rw [h] at hxS
    simpa using hxS
  · refine le_antisymm hES fun x hx => ?_
    have : (⟨x, hx⟩ : S) ∈ E.subgroupOf S := by
      rw [h]
      exact Subgroup.mem_top _
    exact this

end CFSG.RankThree.PartOne.MB3
