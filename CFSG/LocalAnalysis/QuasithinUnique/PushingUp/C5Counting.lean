module

public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import CFSG.Shared.Mathlib.GroupTheory.Index
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

namespace CFSG.QuasithinUnique.C5

open Subgroup

variable {G : Type*} [Group G]

theorem card_sup_mul_card_inf_of_le_normalizer [Finite G] {A B : Subgroup G}
    (h : A ≤ normalizer (B : Set G)) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have h1 := card_eq_card_mul_relIndex (le_sup_right : B ≤ A ⊔ B)
  have h2 := card_eq_card_mul_relIndex (inf_le_left : A ⊓ B ≤ A)
  have h3 : (A ⊓ B).relIndex A = B.relIndex A := by
    rw [inf_comm]; exact Subgroup.inf_relIndex_right B A
  rw [h1, h2, relIndex_sup_eq_of_le_normalizer h, h3]
  ring

theorem eq_of_relIndex_eq {H X K : Subgroup G} (hHX : H ≤ X) (hXK : X ≤ K)
    (h : H.relIndex X = H.relIndex K) (hfin : H.relIndex K ≠ 0) : X = K := by
  have h1 := Subgroup.relIndex_mul_relIndex H X K hHX hXK
  rw [h] at h1
  have h2 : X.relIndex K = 1 := by
    have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfin) (h1.trans (mul_one _).symm)
    exact this
  exact le_antisymm hXK (Subgroup.relIndex_eq_one.mp h2)

theorem relIndex_le_of_le [Finite G] {H X K : Subgroup G} (h1 : H ≤ X) (h2 : X ≤ K) :
    H.relIndex X ≤ H.relIndex K := by
  have := Subgroup.relIndex_mul_relIndex H X K h1 h2
  have hpos : 0 < X.relIndex K :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := X.subgroupOf K))
  calc H.relIndex X = H.relIndex X * 1 := (mul_one _).symm
    _ ≤ H.relIndex X * X.relIndex K := Nat.mul_le_mul_left _ hpos
    _ = H.relIndex K := this

theorem relIndex_le_of_le_left [Finite G] {H C : Subgroup G} (h : H ≤ C) (Q : Subgroup G) :
    C.relIndex Q ≤ H.relIndex Q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H.subgroupOf Q)))
    (Subgroup.relIndex_dvd_of_le_left Q h)

end CFSG.QuasithinUnique.C5

end

namespace CFSG.Quasithin.MS93.S4A.N441
open CFSG.Quasithin
open CFSG.QuasithinUnique
open CFSG.Quasithin.MS93
open scoped commutatorElement

public theorem commutator_sup_right_le {Γ : Type*} [Group Γ] {H₁ H₂ A N : Subgroup Γ}
    (hN₁ : H₁ ≤ Subgroup.normalizer (N : Set Γ)) (hN₂ : H₂ ≤ Subgroup.normalizer (N : Set Γ))
    (h₁ : ⁅A, H₁⁆ ≤ N) (h₂ : ⁅A, H₂⁆ ≤ N) : ⁅A, H₁ ⊔ H₂⁆ ≤ N := by
  let S : Subgroup Γ :=
    { carrier := {y | y ∈ Subgroup.normalizer (N : Set Γ) ∧ ∀ x ∈ A, ⁅y, x⁆ ∈ N}
      one_mem' := ⟨one_mem _, fun x _ => by simp⟩
      mul_mem' := by
        rintro y₁ y₂ ⟨hy₁, k₁⟩ ⟨hy₂, k₂⟩
        refine ⟨mul_mem hy₁ hy₂, fun x hx => ?_⟩
        have e : ⁅y₁ * y₂, x⁆ = y₁ * ⁅y₂, x⁆ * y₁⁻¹ * ⁅y₁, x⁆ := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact mul_mem ((Subgroup.mem_normalizer_iff.mp hy₁ _).mp (k₂ x hx)) (k₁ x hx)
      inv_mem' := by
        rintro y ⟨hy, k⟩
        refine ⟨inv_mem hy, fun x hx => ?_⟩
        have e : ⁅y⁻¹, x⁆ = y⁻¹ * ⁅y, x⁆⁻¹ * y := by
          simp only [commutatorElement_def]; group
        rw [e]
        have hy' : y⁻¹ ∈ Subgroup.normalizer (N : Set Γ) := inv_mem hy
        have := (Subgroup.mem_normalizer_iff.mp hy' _).mp (inv_mem (k x hx))
        simpa [mul_assoc] using this }
  have hS : H₁ ⊔ H₂ ≤ S := by
    refine sup_le (fun y hy => ⟨hN₁ hy, fun x hx => ?_⟩) (fun y hy => ⟨hN₂ hy, fun x hx => ?_⟩)
    · rw [← commutatorElement_inv]
      exact inv_mem (h₁ (Subgroup.commutator_mem_commutator hx hy))
    · rw [← commutatorElement_inv]
      exact inv_mem (h₂ (Subgroup.commutator_mem_commutator hx hy))
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [← commutatorElement_inv]
  exact inv_mem ((hS hy).2 x hx)

end CFSG.Quasithin.MS93.S4A.N441
