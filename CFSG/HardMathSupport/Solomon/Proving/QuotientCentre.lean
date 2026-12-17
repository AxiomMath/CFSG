module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group
import CFSG.Mathlib.GroupTheory.QuotientGroup.Defs

public section

namespace CFSG.HardMathSupport.Solomon.Proving

variable {H : Type} [Group H]

theorem center_quotient_eq_bot_of_generators (Z : Subgroup H) [Z.Normal] (S : Set H)
    (hZ : ∀ g : H, (∀ s ∈ S, g * s * g⁻¹ * s⁻¹ ∈ Z) → g ∈ Z) :
    Subgroup.center (H ⧸ Z) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hc : ∀ s ∈ S, g * s * g⁻¹ * s⁻¹ ∈ Z := by
    intro s _
    exact (mk_commute_iff_commutator_mem Z g s).1
      (Subgroup.mem_center_iff.1 hx (QuotientGroup.mk s)).symm
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hZ g hc

end CFSG.HardMathSupport.Solomon.Proving
