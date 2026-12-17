module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.EvenSporadicStandard.Induction.AutBound

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem conj_mem_of_closed [Finite G] (gens E : Set G)
    (hE : ∀ e ∈ E, ∀ g ∈ gens, g * e * g⁻¹ ∈ E) :
    ∀ h ∈ Subgroup.closure gens, ∀ e ∈ E, h * e * h⁻¹ ∈ E := by
  intro h hh e he
  have hh' : h ∈ Submonoid.closure gens := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact hh
  clear hh
  induction hh' using Submonoid.closure_induction_left with
  | one => simpa using he
  | mul_left x hx y _ ih =>
    have := hE _ ih x hx
    simpa [mul_assoc] using this

theorem cover_of_sylow [Finite G] {p : ℕ} [Fact p.Prime] (T : Sylow p G) (S : Set G)
    (hS : ∀ n z, z ∈ S → n * z * n⁻¹ ∈ S)
    (hT : ∀ z ∈ (T : Subgroup G), orderOf z = p → z ∈ S) :
    ∀ z : G, orderOf z = p → z ∈ S := by
  intro z hz
  obtain ⟨g, hg⟩ := exists_conj_mem_sylow_of_orderOf T hz
  have hord : orderOf (g * z * g⁻¹) = p := by
    have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z
    simpa [hz] using this
  have h1 := hS g⁻¹ _ (hT _ hg hord)
  simpa [mul_assoc] using h1

end CFSG.EvenSporadicStandard.Induction.AutBound
