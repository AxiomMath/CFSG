module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.Mathlib.GroupTheory.Index_3
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_4

public section

namespace CFSG.EvenSporadicStandard.M22Std

open Subgroup

variable {G : Type} [Group G]

theorem mem_sup_zpowers_invol {A : Subgroup G} {w : G} (hw2 : w * w = 1)
    (hwN : ∀ a, a ∈ A ↔ w * a * w⁻¹ ∈ A) {k : G} (hk : k ∈ A ⊔ zpowers w) :
    k ∈ A ∨ ∃ a ∈ A, k = w * a := by
  have hle : zpowers w ≤ normalizer (A : Set G) :=
    Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff.2 hwN)
  have h := Subgroup.coe_mul_of_left_le_normalizer_right (zpowers w) A hle
  rw [sup_comm] at hk
  have hk' : k ∈ ((zpowers w ⊔ A : Subgroup G) : Set G) := hk
  rw [h] at hk'
  obtain ⟨c, hc, a, ha, rfl⟩ := hk'
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  rcases zpow_eq_one_or_eq hw2 n with h1 | h1
  · left
    simpa [h1] using ha
  · right
    exact ⟨a, ha, by simp [h1]⟩

theorem card_sup_zpowers_invol {A : Subgroup G} {w : G} (hw2 : w * w = 1)
    (hwN : ∀ a, a ∈ A ↔ w * a * w⁻¹ ∈ A) (hwA : w ∉ A) :
    Nat.card ↥(A ⊔ zpowers w) = 2 * Nat.card A := by
  have hle : zpowers w ≤ normalizer (A : Set G) :=
    Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff.2 hwN)
  have h := GroupTheory.card_sup_mul_card_inf_of_normalizes hle
  have hw1 : w ≠ 1 := fun h1 => hwA (h1 ▸ A.one_mem)
  have hbot : A ⊓ zpowers w = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxA, hxw⟩ := Subgroup.mem_inf.1 hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hxw
    rcases zpow_eq_one_or_eq hw2 n with h1 | h1
    · rw [h1]; exact Subgroup.one_mem _
    · exact absurd (h1 ▸ hxA) hwA
  rw [hbot, Subgroup.card_bot, mul_one, card_zpowers_of_involution hw2 hw1] at h
  rw [h]
  ring

theorem normalizes_of_centralizes {A : Subgroup G} {w : G} (hw : ∀ a ∈ A, w * a = a * w) :
    ∀ a, a ∈ A ↔ w * a * w⁻¹ ∈ A := by
  intro a
  constructor
  · intro ha
    rw [hw a ha]
    simpa using ha
  · intro ha
    have h := hw _ ha
    have h2 : w * a * w⁻¹ = a := by
      calc w * a * w⁻¹ = w⁻¹ * (w * (w * a * w⁻¹)) := by group
        _ = w⁻¹ * ((w * a * w⁻¹) * w) := by rw [h]
        _ = a := by group
    rwa [h2] at ha

variable [Finite G]

end CFSG.EvenSporadicStandard.M22Std
