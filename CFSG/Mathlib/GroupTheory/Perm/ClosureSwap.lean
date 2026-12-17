module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.ClosureSwap`

Lemmas about notions from `Mathlib.GroupTheory.Perm.ClosureSwap` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem endU_exists_noncomm_pair {M : Type} [Group M] {S : Set M}
    (ψ : ↥(Subgroup.closure S) ≃* Equiv.Perm (Fin 4))
    (hψ : ∀ (x : M) (hx : x ∈ Subgroup.closure S), x ∈ S ↔ (ψ ⟨x, hx⟩).IsSwap) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ * x₂ ≠ x₂ * x₁ := by
  set p₁ := ψ.symm (Equiv.swap (0 : Fin 4) 1) with hp₁
  set p₂ := ψ.symm (Equiv.swap (1 : Fin 4) 2) with hp₂
  have e1 : ψ p₁ = Equiv.swap 0 1 := ψ.apply_symm_apply _
  have e2 : ψ p₂ = Equiv.swap 1 2 := ψ.apply_symm_apply _
  have hs₁ : (ψ ⟨(p₁ : M), p₁.2⟩).IsSwap := by
    rw [show (⟨(p₁ : M), p₁.2⟩ : ↥(Subgroup.closure S)) = p₁ from rfl, e1]
    exact ⟨0, 1, by decide, rfl⟩
  have hs₂ : (ψ ⟨(p₂ : M), p₂.2⟩).IsSwap := by
    rw [show (⟨(p₂ : M), p₂.2⟩ : ↥(Subgroup.closure S)) = p₂ from rfl, e2]
    exact ⟨1, 2, by decide, rfl⟩
  refine ⟨p₁, (hψ _ p₁.2).mpr hs₁, p₂, (hψ _ p₂.2).mpr hs₂, fun heq => ?_⟩
  have hp : p₁ * p₂ = p₂ * p₁ := Subtype.ext heq
  have h12 : (Equiv.swap (0 : Fin 4) 1) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  apply h12
  have := congrArg ψ hp
  rw [map_mul, map_mul, e1, e2] at this
  exact this

theorem isConj_of_isSwap {τ τ' : Equiv.Perm (Fin 5)} (h : τ.IsSwap) (h' : τ'.IsSwap) :
    IsConj τ τ' := by
  obtain ⟨a, b, hab, rfl⟩ := h
  obtain ⟨c, d, hcd, rfl⟩ := h'
  exact Equiv.Perm.isConj_swap hab hcd

end CFSG
