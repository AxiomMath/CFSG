module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Quotient`

Lemmas about notions from `Mathlib.Data.Fintype.Quotient` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem fpf_inverts {V : Type*} [Group V] [Finite V] (φ : V ≃* V) (hφ : ∀ v, φ (φ v) = v)
    (hfix : ∀ v, φ v = v → v = 1) : ∀ v, φ v = v⁻¹ := by
  have hinj : Function.Injective (fun x : V => x⁻¹ * φ x) := by
    intro x y hxy
    have h1 : x⁻¹ * φ x = y⁻¹ * φ y := hxy
    have h : φ (y * x⁻¹) = y * x⁻¹ := by
      rw [map_mul, map_inv]
      calc φ y * (φ x)⁻¹ = y * (y⁻¹ * φ y) * (x⁻¹ * φ x)⁻¹ * x⁻¹ := by group
        _ = y * (x⁻¹ * φ x) * (x⁻¹ * φ x)⁻¹ * x⁻¹ := by rw [← h1]
        _ = y * x⁻¹ := by group
    exact (mul_inv_eq_one.1 (hfix _ h)).symm
  intro v
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 hinj v
  rw [← hx, map_mul, map_inv, hφ]
  group

end CFSG
