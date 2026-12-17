module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.HardMathSupport.Lang.UnitaryAutomorphisms

open scoped commutatorElement

variable {L : Type*} [Group L]

theorem fixed_of_mem_commutator (α : L ≃* L) (W : Subgroup L)
    (hfix : ∀ w ∈ W, α w * w⁻¹ ∈ Subgroup.center L) :
    ∀ c ∈ ⁅W, W⁆, α c = c := by
  have key : ⁅W, W⁆ ≤ MonoidHom.eqLocus (α : L →* L) (MonoidHom.id L) := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨za, hza, hza'⟩ : ∃ z ∈ Subgroup.center L, α a = z * a :=
      ⟨α a * a⁻¹, hfix a ha, by group⟩
    obtain ⟨zb, hzb, hzb'⟩ : ∃ z ∈ Subgroup.center L, α b = z * b :=
      ⟨α b * b⁻¹, hfix b hb, by group⟩
    show α ⁅a, b⁆ = ⁅a, b⁆
    rw [map_commutatorElement, hza', hzb', commutatorElement_central_mul_left hza,
      comm_central_mul_right hzb]
  intro c hc
  exact key hc

end CFSG.HardMathSupport.Lang.UnitaryAutomorphisms
