
module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4CentralizerH11Base1

public import CFSG.Sporadic.Schreier.J4SOdd276
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4CentralizerH11Base
import CFSG.Mathlib.Data.Array
import Certificates.Kernel.J4Count.HOrder
import Certificates.Kernel.J4Count.KFacts
import Certificates.Kernel.SporSch.J4S.H11P
import CFSG.Shared.Certificates.Kernel.J4Count.KFacts
import CFSG.Shared.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4CentralizerH11Base1

public noncomputable section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.SmallF2.Native
open scoped Matrix

theorem card_centralizer_K_a276_le :
    Nat.card (Subgroup.centralizer {a276} ⊓ K : Subgroup J) ≤ 11 := by
  set D : Subgroup J := Subgroup.centralizer {a276} ⊓ K with hD
  have hDK : D ≤ K := inf_le_right
  have hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card D → p = 11 := by
    intro p hpp hdvd
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := D) p hdvd
    have hcD : (c : J) ∈ (Subgroup.centralizer {a276} ⊓ K : Subgroup J) := c.2
    have hcK : (c : J) ∈ K := (Subgroup.mem_inf.1 hcD).2
    have hcc : (c : J) * a276 = a276 * c := by
      have h := (Subgroup.mem_inf.1 hcD).1
      have h2 := Subgroup.mem_centralizer_singleton_iff.1 h
      exact h2
    have ho : orderOf (c : J) = p := by rw [← hc]; exact (Subgroup.orderOf_coe c)
    have h1023 : (c : J) ^ 1023 = 1 := by
      have h := pow_1024_of_commute hcK hcc
      have e : (c : J) ^ 1024 = (c : J) * (c : J) ^ 1023 := by rw [← pow_succ']
      rw [e] at h
      exact (mul_eq_left.1 h)
    have hp1023 : p ∣ 1023 := ho ▸ orderOf_dvd_of_pow_eq_one h1023
    have hpK : p ∣ Nat.card K := (hdvd.trans (Subgroup.card_dvd_of_le hDK))
    rw [card_K_eq] at hpK
    have h1023' : p ∣ 3 * 11 * 31 := by norm_num; exact hp1023
    rcases (Nat.Prime.dvd_mul hpp).1 h1023' with h | h
    · rcases (Nat.Prime.dvd_mul hpp).1 h with h | h
      · have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).1 h
        subst h3
        exfalso
        have hk3 : (c : J) ^ 3 = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
        rcases eq_one_or_card_lt_of_pow_three hcK hcc hk3 with h1 | hlt
        · rw [h1, orderOf_one] at ho
          omega
        · have := four_le_card_centralizer_three (K_le_H hcK) ho
          omega
      · exact (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).1 h
    · exfalso
      have h31 : p = 31 := (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).1 h
      subst h31
      revert hpK
      norm_num
  have hm := Nat.eq_prime_pow_of_unique_prime_dvd (p := 11)
    (Nat.card_pos (α := D)).ne' fun {q} hq hdvd => hp q hq hdvd
  generalize (Nat.card D).primeFactorsList.length = m at hm
  rw [hm]
  by_contra hlt
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m ≤ 1 := by omega
    interval_cases m <;> simp_all
  have h1 : 11 ^ 2 ∣ Nat.card K := by
    refine (pow_dvd_pow 11 hm2).trans ?_
    rw [← hm]
    exact Subgroup.card_dvd_of_le hDK
  rw [card_K_eq] at h1
  revert h1
  norm_num

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
