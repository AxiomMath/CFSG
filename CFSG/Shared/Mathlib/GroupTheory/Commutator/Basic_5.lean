module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.SignalizerFunctorTheorem.IsSectionOf
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem commutator_eq_top_of_simple [IsSimpleGroup X] (hnc : ∃ x y : X, x * y ≠ y * x) :
    ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆) with h | h
  · exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    have hmem : ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hxy hmem
  · exact h

end CFSG.SignalizerFunctorTheorem.IsSectionOf
