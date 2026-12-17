module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.Quasithin.H13.GM22

open Equiv

theorem perm3_centralizer_swap :
    ∀ τ σ : Perm (Fin 3), τ.supportFinset.card = 2 → σ * τ = τ * σ → σ = 1 ∨ σ = τ := by
  decide +kernel

theorem perm3_exists_noncomm :
    ∀ τ : Perm (Fin 3), τ.supportFinset.card = 2 → ∃ ρ : Perm (Fin 3), ρ * τ ≠ τ * ρ := by
  decide +kernel

theorem perm3_coset_cover :
    ∀ τ ρ κ : Perm (Fin 3), τ.supportFinset.card = 2 → ρ * τ ≠ τ * ρ →
      κ * τ = τ * κ ∨ (κ * ρ⁻¹) * τ = τ * (κ * ρ⁻¹) ∨
        (κ * (ρ * τ)⁻¹) * τ = τ * (κ * (ρ * τ)⁻¹) := by
  decide +kernel

theorem perm3_noncomm_conj :
    ∀ τ σ : Perm (Fin 3), τ.supportFinset.card = 2 → σ * τ ≠ τ * σ →
      (σ⁻¹ * τ * σ) * τ ≠ τ * (σ⁻¹ * τ * σ) ∧ (σ * τ * σ⁻¹) * τ ≠ τ * (σ * τ * σ⁻¹) := by
  decide +kernel

theorem perm3_prod_order :
    ∀ τ σ : Perm (Fin 3), τ.supportFinset.card = 2 → σ * τ ≠ τ * σ →
      (τ * (σ⁻¹ * τ * σ)) ^ 3 = 1 ∧ τ * (σ⁻¹ * τ * σ) ≠ 1 := by
  decide +kernel

theorem perm3_swap_sq : ∀ τ : Perm (Fin 3), τ.supportFinset.card = 2 → τ ^ 2 = 1 := by
  decide +kernel

theorem perm3_gen_conj :
    ∀ τ σ κ : Perm (Fin 3), τ.supportFinset.card = 2 → σ * τ ≠ τ * σ →
      κ = 1 ∨ κ = τ ∨ κ = σ⁻¹ * τ * σ ∨ κ = τ * (σ⁻¹ * τ * σ) ∨ κ = (σ⁻¹ * τ * σ) * τ ∨
        κ = τ * (σ⁻¹ * τ * σ) * τ := by
  decide +kernel

end CFSG.Quasithin.H13.GM22
