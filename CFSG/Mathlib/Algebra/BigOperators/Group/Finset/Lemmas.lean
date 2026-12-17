module

public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Algebra.BigOperators.Group.Finset.Lemmas`

Lemmas about notions from `Mathlib.Algebra.BigOperators.Group.Finset.Lemmas` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma s16e_e9_count {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hsum : ∑ i, f i = 6) (heven : ∀ i, Even (f i))
    (hconst : ∀ i j, f i ≠ 0 → f j ≠ 0 → f i = f j) (hne6 : ∀ i, f i ≠ 6) :
    (Finset.univ.filter (fun i => f i ≠ 0)).card = 3 ∧ ∀ i, f i ≠ 0 → f i = 2 := by
  classical
  set S := Finset.univ.filter (fun i => f i ≠ 0) with hS
  have hsumS : ∑ i ∈ S, f i = 6 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hi
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact not_not.mp hi
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsumS
    exact absurd hsumS (by norm_num)
  obtain ⟨i₀, hi₀⟩ := hSne
  have hfi₀ : f i₀ ≠ 0 := by simpa [hS] using hi₀
  set c := f i₀ with hc
  have hc0 : c ≠ 0 := hfi₀
  have hconstS : ∀ i ∈ S, f i = c := by
    intro i hi
    exact hconst i i₀ (by simpa [hS] using hi) hfi₀
  have hSsumc : S.card * c = 6 := by
    rw [← hsumS, Finset.sum_congr rfl hconstS, Finset.sum_const, smul_eq_mul]
  have hcdvd : c ∣ 6 := ⟨S.card, by rw [mul_comm]; exact hSsumc.symm⟩
  have hc2 : c = 2 := by
    obtain ⟨k, hk⟩ := heven i₀
    rw [← hc] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hc0 (by omega)
    have hk1 : k ≤ 3 := by
      have hle : k + k ≤ 6 := Nat.le_of_dvd (by norm_num) (by rwa [hk] at hcdvd)
      omega
    have hk2 : k ≠ 2 := by
      rintro rfl
      rw [show c = 2 + 2 from hk] at hcdvd
      norm_num at hcdvd
    have hk3 : k ≠ 3 := by
      rintro rfl
      exact hne6 i₀ (by rw [← hc, hk])
    omega
  have hScard : S.card = 3 := by
    rw [hc2] at hSsumc
    omega
  refine ⟨hScard, ?_⟩
  intro i hi
  rw [hconst i i₀ hi hfi₀]
  exact hc.symm.trans hc2

end CFSG
