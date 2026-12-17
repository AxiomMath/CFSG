module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Tactic.NormNum.NatFactorial

/-!
# `CFSG.eq_bot_of_normal_isPGroup_sym_five`

A lemma about notions from `Mathlib.GroupTheory.PGroup`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem eq_bot_of_normal_isPGroup_sym_five (M : Subgroup (Equiv.Perm (Fin 5)))
    (hMnormal : M.Normal) (hM : IsPGroup 2 M) : M = ⊥ := by
  have hcard8 : Nat.card M ∣ 8 := by
    obtain ⟨n, hn⟩ := hM.exists_card_eq
    rw [hn]
    have hdvd : 2 ^ n ∣ 120 := by
      have h := Subgroup.card_subgroup_dvd_card M
      rw [hn, Nat.card_perm, Nat.card_fin] at h
      norm_num at h
      exact h
    have hn3 : n ≤ 3 := by
      by_contra h
      have h4 : 4 ≤ n := by omega
      have h16 : (2 : ℕ) ^ 4 ∣ 120 := (pow_dvd_pow 2 h4).trans hdvd
      norm_num at h16
    simpa using Nat.pow_dvd_pow 2 hn3
  have hpow : ∀ x ∈ M, x ^ 8 = 1 := fun x hx =>
    orderOf_dvd_iff_pow_eq_one.mp ((Subgroup.orderOf_dvd_natCard M hx).trans hcard8)
  have hcheck : ∀ g : Equiv.Perm (Fin 5), g ≠ 1 → g ^ 8 = 1 →
      ∃ h : Equiv.Perm (Fin 5), (h * g * h⁻¹ * g⁻¹) ^ 8 ≠ 1 := by
    decide +kernel
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  obtain ⟨h, hh⟩ := hcheck g hg1 (hpow g hg)
  exact hh (hpow _ (by
    have hconj : h * g * h⁻¹ ∈ M := hMnormal.conj_mem g hg h
    exact mul_mem hconj (inv_mem hg)))

end CFSG
