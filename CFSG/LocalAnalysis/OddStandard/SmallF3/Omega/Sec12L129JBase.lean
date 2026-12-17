module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Sylow
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

variable {G : Type} [Group G]

theorem sec12J_V_le_sylow [Finite G] {V R0 : Subgroup G} (hV2 : IsPGroup 2 V)
    (hR0 : IsSylow2Of R0 (normalizer (V : Set G))) : V ≤ R0 := by
  have h1 : IsPGroup 2 ↥(R0 ⊔ V) := hR0.2.1.to_sup_of_normal_right' hV2 hR0.1
  have h2 : R0 ⊔ V ≤ normalizer (V : Set G) := sup_le hR0.1 Subgroup.le_normalizer
  have h3 := IsSylow2Of.eq_of_le hR0 h2 h1 le_sup_left
  rw [← h3]
  exact le_sup_right

theorem sec12J_twoElem_mem {V O : Subgroup G} (hV2 : ∀ v ∈ V, v * v = 1)
    (hVO : ∀ v ∈ V, ∀ o ∈ O, v * o = o * v) (hO : ∀ o ∈ O, Odd (orderOf o)) {g : G}
    (hg : g ∈ V ⊔ O) (hg2 : ∃ m : ℕ, g ^ (2 ^ m) = 1) : g ∈ V := by
  obtain ⟨v, hv, o, ho, rfl⟩ := exists_mul_of_mem_sup_of_comm hVO hg
  obtain ⟨m, hm⟩ := hg2
  have hc : Commute v o := hVO v hv o ho
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [pow_zero, pow_one] at hm
    rw [hm]
    exact V.one_mem
  · have hv1 : v ^ (2 ^ m) = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hv2 : v ^ 2 = 1 := by rw [pow_two]; exact hV2 v hv
      rw [pow_succ', pow_mul, hv2, one_pow]
    rw [hc.mul_pow, hv1, one_mul] at hm
    have ho1 : o = 1 := by
      have hdvd : orderOf o ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one hm
      have hcop : Nat.Coprime (orderOf o) (2 ^ m) :=
        (Nat.coprime_two_right.mpr (hO o ho)).pow_right m
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd)
    rw [ho1, mul_one]
    exact hv

end CFSG.OddStandard.SmallF3.Omega
