module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.GroupTheory.GroupAction.CardCommute

namespace CFSG.EvenSporadicStandard.Fin76b.U16
open Subgroup
variable {G : Type*} [Group G] [Finite G]

public theorem cover_by_classes {α : Type*} (X : Set G)
    (hX : ∀ c g, g ∈ X → c * g * c⁻¹ ∈ X) {k : ℕ} (r : Fin k → G) (hr : ∀ j, r j ∈ X)
    (inv : G → α) (hinv : ∀ c g, inv (c * g * c⁻¹) = inv g)
    (hdist : ∀ j j', inv (r j) = inv (r j') → j = j')
    (hsum : ∑ j, Nat.card G / Nat.card (Subgroup.centralizer ({r j} : Set G)) = Nat.card X) :
    ∀ g ∈ X, ∃ j, ∃ c : G, g = c * r j * c⁻¹ := by
  have hmem : ∀ j, ∀ x ∈ MulAction.orbit (ConjAct G) (r j), x ∈ X := by
    intro j x hx
    obtain ⟨c, rfl⟩ := MulAction.mem_orbit_iff.1 hx
    rw [ConjAct.smul_def]
    exact hX _ _ (hr j)
  have hcard : Nat.card (Σ j : Fin k, MulAction.orbit (ConjAct G) (r j)) = Nat.card X := by
    rw [Nat.card_sigma, ← hsum]
    exact Finset.sum_congr rfl fun j _ => card_orbit_conj_eq (r j)
  let φ : (Σ j : Fin k, MulAction.orbit (ConjAct G) (r j)) → X :=
    fun p => ⟨p.2.1, hmem p.1 p.2.1 p.2.2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨j, x, hx⟩ ⟨j', y, hy⟩ hxy
    have hxy' : x = y := congrArg Subtype.val hxy
    subst hxy'
    have h1 : inv x = inv (r j) := by
      obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1 hx
      rw [← hc, ConjAct.smul_def, hinv]
    have h2 : inv x = inv (r j') := by
      obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1 hy
      rw [← hc, ConjAct.smul_def, hinv]
    obtain rfl := hdist j j' (h1.symm.trans h2)
    rfl
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩
  intro g hg
  obtain ⟨⟨j, x, hx⟩, hp⟩ := hbij.2 ⟨g, hg⟩
  have hxg : x = g := congrArg Subtype.val hp
  subst hxg
  obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.1 hx
  exact ⟨j, ConjAct.ofConjAct c, by rw [← hc, ConjAct.smul_def]⟩

end CFSG.EvenSporadicStandard.Fin76b.U16
