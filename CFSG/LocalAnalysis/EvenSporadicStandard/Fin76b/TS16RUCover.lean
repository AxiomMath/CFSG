module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Rank
public import Mathlib.Tactic.Group
import CFSG.Mathlib.GroupTheory.GroupAction.CardCommute

public section

namespace CFSG.EvenSporadicStandard.Fin76b.U16

open Subgroup

variable {G : Type*} [Group G]

section Finite

variable [Finite G]

omit [Finite G] in
theorem card_orbit_subgroup_mul (H : Subgroup G) (r : G) :
    Nat.card {x : G // ∃ h ∈ H, x = h * r * h⁻¹} * Nat.card ↥(H ⊓ centralizer ({r} : Set G)) =
      Nat.card ↥H := by
  let : MulAction ↥H G := MulAction.compHom G ((MulAut.conj : G →* MulAut G).comp H.subtype)
  have hsmul : ∀ (h : ↥H) (x : G), h • x = (h : G) * x * (h : G)⁻¹ := fun h x => rfl
  have h1 := Subgroup.card_mul_index (MulAction.stabilizer (↥H) r)
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h1
  have e1 : Nat.card (MulAction.orbit (↥H) r) = Nat.card {x : G // ∃ h ∈ H, x = h * r * h⁻¹} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, h.2, (hsmul h r).symm ▸ rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  have e2 : Nat.card (MulAction.stabilizer (↥H) r) = Nat.card ↥(H ⊓ centralizer ({r} : Set G)) := by
    refine Nat.card_congr
      { toFun := fun h => ⟨(h.1 : G), h.1.2, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
        invFun := fun x => ⟨⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩, ?_⟩
        left_inv := fun h => rfl
        right_inv := fun x => rfl }
    · have h2 : (h.1 • r : G) = r := h.2
      rw [hsmul] at h2
      calc (h.1 : G) * r = ((h.1 : G) * r * (h.1 : G)⁻¹) * (h.1 : G) := by group
        _ = r * (h.1 : G) := by rw [h2]
    · show (⟨x.1, _⟩ : ↥H) • r = r
      rw [hsmul]
      have h3 := Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 x.2).2
      calc (x : G) * r * (x : G)⁻¹ = (r * (x : G)) * (x : G)⁻¹ := by rw [h3]
        _ = r := by group
  rw [e1, e2] at h1
  rw [mul_comm]
  exact h1

theorem single_orbit (H : Subgroup G) (X : Set G) (hX : ∀ h ∈ H, ∀ g ∈ X, h * g * h⁻¹ ∈ X)
    {r : G} (hr : r ∈ X)
    (hcard : Nat.card ↥H = Nat.card X * Nat.card ↥(H ⊓ centralizer ({r} : Set G))) :
    ∀ g ∈ X, ∃ h ∈ H, g = h * r * h⁻¹ := by
  have hpos : 0 < Nat.card ↥(H ⊓ centralizer ({r} : Set G)) := Nat.card_pos
  have h1 := card_orbit_subgroup_mul H r
  set O : Set G := {x : G | ∃ h ∈ H, x = h * r * h⁻¹} with hO
  have hOX : O ⊆ X := by
    rintro _ ⟨h, hh, rfl⟩
    exact hX h hh r hr
  have hcardO : Nat.card O = Nat.card X := by
    have e : Nat.card O = Nat.card {x : G // ∃ h ∈ H, x = h * r * h⁻¹} := rfl
    rw [e] at *
    have : Nat.card {x : G // ∃ h ∈ H, x = h * r * h⁻¹} *
        Nat.card ↥(H ⊓ centralizer ({r} : Set G)) =
        Nat.card X * Nat.card ↥(H ⊓ centralizer ({r} : Set G)) := by rw [h1, hcard]
    exact Nat.eq_of_mul_eq_mul_right hpos this
  have hfin : X.Finite := Set.toFinite X
  have hsub : X ⊆ O := by
    have h2 : O.ncard = X.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact hcardO
    exact (Set.eq_of_subset_of_ncard_le hOX h2.ge hfin).ge
  intro g hg
  exact hsub hg

end Finite

end CFSG.EvenSporadicStandard.Fin76b.U16
