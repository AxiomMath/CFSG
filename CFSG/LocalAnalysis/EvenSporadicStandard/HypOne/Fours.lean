module

public import CFSG.LocalAnalysis.EvenSmallLie.CyclicKernel

public section

namespace CFSG.EvenSporadicStandard.HypOne

open Subgroup CFSG.EvenSmallLie

theorem foursGroupCondition_of_reps {Y : Type*} [Group Y] (reps : List (MulAut Y))
    (hcover : ∀ φ : MulAut Y, φ * φ = 1 → (∀ m : Y, φ ≠ MulAut.conj m) →
      ∃ ρ ∈ reps, ∃ ψ : MulAut Y, φ = ψ * ρ * ψ⁻¹)
    (hwit : ∀ ρ ∈ reps, ∃ l : Y, (l * (ρ l)⁻¹) ^ 2 = 1 ∧ l * (ρ l)⁻¹ ∉ center Y) :
    FoursGroupCondition Y := by
  intro φ hφ hout
  obtain ⟨ρ, hρ, ψ, hc⟩ := hcover φ hφ hout
  obtain ⟨l, hl1, hl2⟩ := hwit ρ hρ
  refine ⟨ψ l, ?_, ?_⟩
  all_goals
    have hφl : φ (ψ l) = ψ (ρ l) := by
      rw [hc]
      simp [MulAut.mul_apply]
    have hv : ψ l * (φ (ψ l))⁻¹ = ψ (l * (ρ l)⁻¹) := by
      rw [hφl, map_mul, map_inv]
  · rw [hv, ← map_pow, hl1, map_one]
  · rw [hv]
    intro hmem
    apply hl2
    generalize l * (ρ l)⁻¹ = v at hmem ⊢
    rw [mem_center_iff] at hmem ⊢
    intro g
    apply ψ.injective
    rw [map_mul, map_mul]
    exact hmem (ψ g)

end CFSG.EvenSporadicStandard.HypOne
