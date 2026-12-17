module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Basic
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.OddStandard.SmallF3.FritzII

open Subgroup CFSG.OddStandard.SmallF3.HarrisU33

variable {G : Type} [Group G] {x₁ x₂ : G}

theorem fzc_sy3_coord (hc : x₁ * x₂ = x₂ * x₁) (h₁ : orderOf x₁ = 4) (h₂ : orderOf x₂ = 4)
    {e : G} (he : e ∈ baseGrp x₁ x₂) : ∃ i j : ℕ, i < 4 ∧ j < 4 ∧ e = x₁ ^ i * x₂ ^ j := by
  obtain ⟨i, j, rfl⟩ := mem_closure_pair_of_commute hc he
  have e₁ : x₁ ^ 4 = 1 := by rw [← h₁]; exact pow_orderOf_eq_one x₁
  have e₂ : x₂ ^ 4 = 1 := by rw [← h₂]; exact pow_orderOf_eq_one x₂
  obtain ⟨m, hm, hm'⟩ := fzc_sy3_zpow_lt (by norm_num) e₁ i
  obtain ⟨n, hn, hn'⟩ := fzc_sy3_zpow_lt (by norm_num) e₂ j
  exact ⟨m, n, hm, hn, by rw [hm', hn']⟩

theorem fzc_sy3_coord_eq (h₁ : orderOf x₁ = 4) (h₂ : orderOf x₂ = 4)
    (hinf : zpowers x₁ ⊓ zpowers x₂ = ⊥) {i j k l : ℕ} :
    x₁ ^ i * x₂ ^ j = x₁ ^ k * x₂ ^ l ↔ i % 4 = k % 4 ∧ j % 4 = l % 4 := by
  have e₁ : x₁ ^ 4 = 1 := by rw [← h₁]; exact pow_orderOf_eq_one x₁
  have e₂ : x₂ ^ 4 = 1 := by rw [← h₂]; exact pow_orderOf_eq_one x₂
  constructor
  · intro h
    have hL : x₁ ^ (3 * k) * (x₁ ^ i * x₂ ^ j) * x₂ ^ (3 * j) = x₁ ^ (i + 3 * k) := by
      calc x₁ ^ (3 * k) * (x₁ ^ i * x₂ ^ j) * x₂ ^ (3 * j)
          = x₁ ^ (3 * k + i) * x₂ ^ (4 * j) := by
            rw [pow_add, show 4 * j = j + 3 * j by ring, pow_add x₂ j]; group
        _ = x₁ ^ (i + 3 * k) := by rw [pow_mul, e₂, one_pow, mul_one, Nat.add_comm]
    have hR : x₁ ^ (3 * k) * (x₁ ^ k * x₂ ^ l) * x₂ ^ (3 * j) = x₂ ^ (l + 3 * j) := by
      calc x₁ ^ (3 * k) * (x₁ ^ k * x₂ ^ l) * x₂ ^ (3 * j)
          = x₁ ^ (4 * k) * x₂ ^ (l + 3 * j) := by
            rw [show 4 * k = 3 * k + k by ring, pow_add, pow_add x₂ l]; group
        _ = x₂ ^ (l + 3 * j) := by rw [pow_mul, e₁, one_pow, one_mul]
    have hkey : x₁ ^ (i + 3 * k) = x₂ ^ (l + 3 * j) := by rw [← hL, ← hR, h]
    have hmem : x₁ ^ (i + 3 * k) ∈ zpowers x₁ ⊓ zpowers x₂ := by
      refine ⟨pow_mem (mem_zpowers x₁) _, ?_⟩
      rw [hkey]
      exact pow_mem (mem_zpowers x₂) _
    rw [hinf, mem_bot] at hmem
    have hmem' : x₂ ^ (l + 3 * j) = 1 := by rw [← hkey, hmem]
    have d₁ : 4 ∣ i + 3 * k := by rw [← h₁]; exact orderOf_dvd_of_pow_eq_one hmem
    have d₂ : 4 ∣ l + 3 * j := by rw [← h₂]; exact orderOf_dvd_of_pow_eq_one hmem'
    omega
  · rintro ⟨hi, hj⟩
    rw [pow_eq_pow_mod_four e₁ i, pow_eq_pow_mod_four e₂ j, pow_eq_pow_mod_four e₁ k,
      pow_eq_pow_mod_four e₂ l, hi, hj]

theorem fzc_sy3_mem_fourGrp (hc : x₁ * x₂ = x₂ * x₁) (h₁ : orderOf x₁ = 4)
    (h₂ : orderOf x₂ = 4) {g : G} :
    g ∈ fourGrp x₁ x₂ ↔ ∃ i j : ℕ, i < 2 ∧ j < 2 ∧ g = x₁ ^ (2 * i) * x₂ ^ (2 * j) := by
  have e₁ : x₁ ^ 4 = 1 := by rw [← h₁]; exact pow_orderOf_eq_one x₁
  have e₂ : x₂ ^ 4 = 1 := by rw [← h₂]; exact pow_orderOf_eq_one x₂
  have hcom : Commute x₁ x₂ := hc
  have hz : (x₁ * x₂) ^ 2 = x₁ ^ 2 * x₂ ^ 2 := hcom.mul_pow 2
  have hy : x₂ ^ 2 = (x₁ ^ 2)⁻¹ * (x₁ * x₂) ^ 2 := by rw [hz]; group
  have h2a : ∀ a : ℕ, x₁ ^ (2 * a) = x₁ ^ (2 * (a % 2)) := by
    intro a
    rw [pow_eq_pow_mod_four e₁ (2 * a), pow_eq_pow_mod_four e₁ (2 * (a % 2))]
    congr 1
    omega
  have h2b : ∀ a : ℕ, x₂ ^ (2 * a) = x₂ ^ (2 * (a % 2)) := by
    intro a
    rw [pow_eq_pow_mod_four e₂ (2 * a), pow_eq_pow_mod_four e₂ (2 * (a % 2))]
    congr 1
    omega
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem w hw =>
      rcases hw with rfl | hw
      · exact ⟨1, 0, by norm_num, by norm_num, by simp⟩
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨1, 1, by norm_num, by norm_num, by rw [hz]⟩
    | one => exact ⟨0, 0, by norm_num, by norm_num, by simp⟩
    | mul u v _ _ hu hv =>
      obtain ⟨i, j, -, -, rfl⟩ := hu
      obtain ⟨k, l, -, -, rfl⟩ := hv
      refine ⟨(i + k) % 2, (j + l) % 2, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
        ?_⟩
      rw [← h2a, ← h2b, mul_add, mul_add, pow_add, pow_add]
      have hcm : x₂ ^ (2 * j) * x₁ ^ (2 * k) = x₁ ^ (2 * k) * x₂ ^ (2 * j) :=
        ((hcom.pow_pow (2 * k) (2 * j)).eq).symm
      calc x₁ ^ (2 * i) * x₂ ^ (2 * j) * (x₁ ^ (2 * k) * x₂ ^ (2 * l))
          = x₁ ^ (2 * i) * (x₂ ^ (2 * j) * x₁ ^ (2 * k)) * x₂ ^ (2 * l) := by group
        _ = x₁ ^ (2 * i) * (x₁ ^ (2 * k) * x₂ ^ (2 * j)) * x₂ ^ (2 * l) := by rw [hcm]
        _ = x₁ ^ (2 * i) * x₁ ^ (2 * k) * (x₂ ^ (2 * j) * x₂ ^ (2 * l)) := by group
    | inv u _ hu =>
      obtain ⟨i, j, hi, hj, rfl⟩ := hu
      refine ⟨i, j, hi, hj, ?_⟩
      have hi2 : (x₁ ^ (2 * i))⁻¹ = x₁ ^ (2 * i) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, show 2 * i + 2 * i = 4 * i by ring, pow_mul, e₁,
          one_pow]
      have hj2 : (x₂ ^ (2 * j))⁻¹ = x₂ ^ (2 * j) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, show 2 * j + 2 * j = 4 * j by ring, pow_mul, e₂,
          one_pow]
      rw [mul_inv_rev, hi2, hj2]
      exact ((hcom.pow_pow (2 * i) (2 * j)).eq).symm
  · rintro ⟨i, j, -, -, rfl⟩
    refine mul_mem ?_ ?_
    · rw [pow_mul]
      exact pow_mem (subset_closure (by simp)) i
    · rw [pow_mul, hy]
      exact pow_mem (mul_mem (inv_mem (subset_closure (by simp)))
        (subset_closure (by simp))) j

end CFSG.OddStandard.SmallF3.FritzII
