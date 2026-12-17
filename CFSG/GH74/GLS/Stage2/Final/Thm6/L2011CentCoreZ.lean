module

public import CFSG.Walter.W67.Section6.Util
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.CentCore

open Subgroup CFSG.Walter.W67.Sec6
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem exists_conj_mem_normalizes [Finite G] {X F : Subgroup G}
    (hF : F ≤ normalizer (X : Set G)) (hcop : Nat.Coprime (Nat.card F) (Nat.card X)) {j : G}
    (hj : ∀ f ∈ F, ⁅j, f⁆ ∈ X) : ∃ c ∈ X, ∀ f ∈ F, c⁻¹ * (j * f * j⁻¹) * c ∈ F := by
  have hcop' : Nat.Coprime (Nat.card X) (Nat.card F) := hcop.symm
  set M : Subgroup G := X ⊔ F with hM
  have hXM : X ≤ M := le_sup_left
  have hFM : F ≤ M := le_sup_right
  have hMN : M ≤ normalizer (X : Set G) := sup_le Subgroup.le_normalizer hF
  have hXF : X ⊓ F = ⊥ := (Subgroup.disjoint_of_coprime_natCard hcop').eq_bot
  have hcardM : Nat.card M = Nat.card X * Nat.card F := by
    have h := Stage1.Thm3.Sec4.M.card_sup_mul_card_inf hF
    rw [hXF, Subgroup.card_bot, mul_one] at h
    exact h
  have hrel : X.relIndex M = Nat.card F := by
    have h := Subgroup.relIndex_mul_card X M
    rw [inf_of_le_left hXM, hcardM] at h
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans (mul_comm _ _))
  have hFj : cj j F ≤ M := by
    intro x hx
    rw [mem_cj] at hx
    have hx' : x = ⁅j, j⁻¹ * x * j⁆ * (j⁻¹ * x * j) := by
      simp only [commutatorElement_def]
      group
    rw [hx']
    exact M.mul_mem (hXM (hj _ hx)) (hFM hx)
  have hXFj : X ⊓ cj j F = ⊥ := by
    refine (Subgroup.disjoint_of_coprime_natCard ?_).eq_bot
    rw [card_cj]
    exact hcop'
  have hsup : X ⊔ cj j F = M := by
    refine le_antisymm (sup_le hXM hFj) (sup_le le_sup_left ?_)
    intro f hf
    have hjf : j * f * j⁻¹ ∈ cj j F := conj_mem_cj hf
    have hX : ⁅f, j⁆ ∈ X := by
      rw [← commutatorElement_inv]
      exact X.inv_mem (hj f hf)
    have hf' : f = ⁅f, j⁆ * (j * f * j⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [hf']
    exact (X ⊔ cj j F).mul_mem (Subgroup.mem_sup_left hX) (Subgroup.mem_sup_right hjf)
  obtain ⟨c, hcX, hceq⟩ := exists_conj_complement_in hXM hMN (by rw [hrel]; exact hcop') hFM hFj hXF rfl
    hXFj hsup
  refine ⟨c, hcX, fun f hf => ?_⟩
  have hjf : j * f * j⁻¹ ∈ cj j F := conj_mem_cj hf
  rw [hceq, mem_cj] at hjf
  exact hjf

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.CentCore
