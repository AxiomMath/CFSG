module

public import CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.Defs

public section

open scoped commutatorElement

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv

variable {G : Type*} [Group G]

theorem zOf_le (X : Subgroup G) : zOf X ≤ X := fun _ hx => (mem_zOf_iff.mp hx).1

theorem mem_normalizer_zOf {X : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    g ∈ Subgroup.normalizer (zOf X : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (X : Set G), ∀ x ∈ zOf X, g * x * g⁻¹ ∈ zOf X := by
    intro g hg x hx
    obtain ⟨hxX, hxc⟩ := mem_zOf_iff.mp hx
    refine mem_zOf_iff.mpr ⟨(Subgroup.mem_normalizer_iff.mp hg x).mp hxX, fun w hw => ?_⟩
    have hw' : g⁻¹ * w * g ∈ X := by
      simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hg) w).mp hw
    have hcomm := hxc _ hw'
    calc w * (g * x * g⁻¹) = g * ((g⁻¹ * w * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * w * g)) * g⁻¹ := by rw [hcomm]
      _ = (g * x * g⁻¹) * w := by group
  rw [Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨fun hx => key g hg x hx, fun hx => by simpa [mul_assoc] using key g⁻¹ (inv_mem hg) _ hx⟩

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv
