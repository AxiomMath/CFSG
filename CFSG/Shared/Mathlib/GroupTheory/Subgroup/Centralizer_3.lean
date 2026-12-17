module

public import Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.LocalAnalysis.WeakClosure81.Asch6

public theorem le_of_perfect_le_sup_center {G : Type*} [Group G] {M Z : Subgroup G}
    (hperf : Group.IsPerfect G) (hZ : Z ≤ Subgroup.center G) [Z.Normal]
    (h : (⊤ : Subgroup G) ≤ M ⊔ Z) : (⊤ : Subgroup G) ≤ M := by
  have hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
    rw [← _root_.commutator_def (G := G)]
    exact hperf.commutator_eq_top
  calc (⊤ : Subgroup G) = ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := hG.symm
    _ ≤ ⁅M ⊔ Z, M ⊔ Z⁆ := Subgroup.commutator_mono h h
    _ = ⁅M, M⁆ := commutator_sup_center_eq hZ (X := M)
    _ ≤ M := Subgroup.commutator_le_self M

end CFSG.LocalAnalysis.WeakClosure81.Asch6

namespace CFSG.ComponentClassification.GSThmB.SpMult
open CFSG
open Subgroup
open scoped commutatorElement

public theorem eq_top_of_sup_center {E : Type*} [Group E] [hperf : Group.IsPerfect E]
    {H Z : Subgroup E} (hZ : Z ≤ center E) (hHZ : H ⊔ Z = ⊤) : H = ⊤ := by
  have : Z.Normal := ⟨fun n hn g => by
    rw [mem_center_iff.mp (hZ hn) g, mul_inv_cancel_right]
    exact hn⟩
  have hmem : ∀ x : E, ∃ h ∈ H, ∃ z ∈ Z, h * z = x := by
    intro x
    have hx : x ∈ ((H ⊔ Z : Subgroup E) : Set E) := by rw [hHZ]; exact mem_top x
    rw [Subgroup.mul_normal] at hx
    obtain ⟨h, hh, z, hz, rfl⟩ := hx
    exact ⟨h, hh, z, hz, rfl⟩
  rw [eq_top_iff, ← hperf.commutator_eq_top, commutator_def, Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨h, hh, z, hz, rfl⟩ := hmem x
  obtain ⟨h', hh', z', hz', rfl⟩ := hmem y
  rw [commutatorElement_mul_center (hZ hz) (hZ hz'), commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem hh hh') (inv_mem hh)) (inv_mem hh')

end CFSG.ComponentClassification.GSThmB.SpMult

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSNotAll24

public theorem eq_top_of_mul_center {J : Type*} [Group J] (hJ : commutator J = ⊤) {H : Subgroup J}
    (hH : ∀ x : J, ∃ h ∈ H, ∃ z ∈ Subgroup.center J, x = h * z) : H = ⊤ := by
  have hcomm : commutator J ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    obtain ⟨h₁, hh₁, z₁, hz₁, rfl⟩ := hH g₁
    obtain ⟨h₂, hh₂, z₂, hz₂, rfl⟩ := hH g₂
    rw [ggComm_mul_central_left h₁ (h₂ * z₂) z₁ hz₁,
      commutatorElement_mul_of_mem_center h₁ h₂ z₂ hz₂, commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hh₁ hh₂) (H.inv_mem hh₁)) (H.inv_mem hh₂)
  rw [hJ] at hcomm
  exact top_le_iff.1 hcomm

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSNotAll24

namespace CFSG.AGLEmbedding.KFactProofs.CoverThree.SL3FourGen
open scoped commutatorElement

public theorem eq_one_of_central_deviation {K : Type*} [Group K] (hK : commutator K = ⊤) (α : MulAut K)
    (h : ∀ x, x⁻¹ * α x ∈ Subgroup.center K) : α = 1 := by
  have h1 : ∀ x y : K, α ⁅x, y⁆ = ⁅x, y⁆ := by
    intro x y
    obtain ⟨z₁, hz₁, e₁⟩ : ∃ z ∈ Subgroup.center K, α x = x * z :=
      ⟨_, h x, (mul_inv_cancel_left _ _).symm⟩
    obtain ⟨z₂, hz₂, e₂⟩ : ∃ z ∈ Subgroup.center K, α y = y * z :=
      ⟨_, h y, (mul_inv_cancel_left _ _).symm⟩
    rw [map_commutatorElement, e₁, e₂]
    exact commutatorElement_mul_center hz₁ hz₂
  have hle : commutator K ≤ MonoidHom.eqLocus (α : K →* K) (MonoidHom.id K) :=
    Subgroup.commutator_le.2 fun a _ b _ => h1 a b
  ext x
  exact hle (hK ▸ Subgroup.mem_top x)

end CFSG.AGLEmbedding.KFactProofs.CoverThree.SL3FourGen
