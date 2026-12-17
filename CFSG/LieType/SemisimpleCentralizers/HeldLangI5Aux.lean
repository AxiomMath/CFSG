module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.LieType.SemisimpleCentralizers.HeldLang

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem eq_of_central_displacement [Group.IsPerfect G] (β ζ : G →* G)
    (h : ∀ x, (ζ x)⁻¹ * β x ∈ Subgroup.center G) : β = ζ := by
  have hβζ : ∀ x, β x = ζ x * ((ζ x)⁻¹ * β x) := fun x => by group
  have hcomm : ∀ x : G, ∀ z ∈ Subgroup.center G, ∀ w : G, z * w = w * z :=
    fun x z hz w => (Subgroup.mem_center_iff.1 hz w).symm
  have hle : commutator G ≤ MonoidHom.eqLocus β ζ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    show β ⁅a, b⁆ = ζ ⁅a, b⁆
    rw [map_commutatorElement, map_commutatorElement, hβζ a, hβζ b]
    exact commutatorElement_mul_central_central (hcomm a _ (h a)) (hcomm b _ (h b))
  have htop : commutator G = ⊤ := Group.IsPerfect.commutator_eq_top
  rw [htop] at hle
  ext x
  exact hle (Subgroup.mem_top x)

end CFSG.LieType.SemisimpleCentralizers.HeldLang
