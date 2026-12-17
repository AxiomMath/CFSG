module

import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.GroupTheory

open Equiv

theorem swap_mul_swap_same_inv_apply_fin_three {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (swap i j * swap j k : Perm (Fin 3))⁻¹ i = k ∧
      (swap i j * swap j k : Perm (Fin 3))⁻¹ j = i ∧
      (swap i j * swap j k : Perm (Fin 3))⁻¹ k = j ∧
      ((swap i j * swap j k : Perm (Fin 3)) ^ 2)⁻¹ i = j ∧
      ((swap i j * swap j k : Perm (Fin 3)) ^ 2)⁻¹ j = k ∧
      ((swap i j * swap j k : Perm (Fin 3)) ^ 2)⁻¹ k = i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> decide

theorem card_support_eq_four_of_mul_self_eq_one_not_isSwap_fin_four (σ : Equiv.Perm (Fin 4))
    (h1 : σ ≠ 1) (h2 : σ * σ = 1) (h3 : ¬ σ.IsSwap) : σ.supportFinset.card = 4 := by
  have hne : σ.supportFinset.card ≠ 2 := fun h =>
    h3 (Equiv.Perm.card_supportFinset_eq_two.1 h)
  have key : ∀ σ : Equiv.Perm (Fin 4), σ ≠ 1 → σ * σ = 1 → σ.supportFinset.card ≠ 2 →
      σ.supportFinset.card = 4 := by
    decide
  exact key σ h1 h2 hne

end CFSG.GroupTheory

end
