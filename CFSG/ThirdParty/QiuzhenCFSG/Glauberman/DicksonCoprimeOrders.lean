module

public import Mathlib.GroupTheory.OrderOfElement

namespace CFSG
end CFSG
open CFSG

/-!
# Coprime order lemmas for Dickson families
-/

namespace CFSG.Glauberman
namespace Dickson

universe u

public theorem hsplit_nonsplit_order_coprime (q : ℕ) (hq : 2 ≤ q) :
    Nat.Coprime
      ((q - 1) / Nat.gcd (q - 1) 2)
      ((q + 1) / Nat.gcd (q - 1) 2) := by
  by_cases hq_even : Even q
  · have hq_sub_one_odd : Odd (q - 1) := by
      rw [← Nat.not_even_iff_odd]
      intro heven
      have hparity := (Nat.even_sub (by omega : 1 ≤ q)).mp heven
      exact Nat.not_even_one (hparity.mp hq_even)
    have hgcd : Nat.gcd (q - 1) 2 = 1 :=
      Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
    rw [hgcd]
    simp only [Nat.div_one]
    have hcop : Nat.Coprime (q - 1) ((q - 1) + 2) :=
      (Nat.coprime_self_add_right).mpr hq_sub_one_odd.coprime_two_right
    convert hcop using 1
    omega
  · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hq_even
    have htwo_dvd : 2 ∣ q - 1 := by
      rcases hq_odd with ⟨k, hk⟩
      use k
      omega
    have hgcd : Nat.gcd (q - 1) 2 = 2 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
        (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
    rcases hq_odd with ⟨k, hk⟩
    rw [hgcd]
    have hsub : q - 1 = 2 * k := by omega
    have hadd : q + 1 = 2 * (k + 1) := by omega
    rw [hsub, hadd]
    rw [Nat.mul_div_cancel_left k (by omega),
      Nat.mul_div_cancel_left (k + 1) (by omega)]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)

end Dickson
end CFSG.Glauberman

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.C2516.Four
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound.mem_of_pow_mem_odd {N : Subgroup G} {g : G} (hg : Odd (orderOf g)) {a : ℕ}
    (h : g ^ 2 ^ a ∈ N) : g ∈ N := by
  have hcop : Nat.Coprime (2 ^ a) (orderOf g) :=
    (Nat.Coprime.pow_right a (Odd.coprime_two_right hg)).symm
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hm]
  exact N.pow_mem h m

end CFSG.CGT.PushingUpLit.SolKNA.R4.C2516.Four

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs141f.mem_of_two_of_odd_pow_mem {Y : Subgroup G} {n : G} {s m : ℕ} (hs : n ^ 2 ^ s = 1)
    (hm : Odd m) (hnm : n ^ m ∈ Y) : n ∈ Y := by
  have hcop : Nat.Coprime m (2 ^ s) := Nat.Coprime.pow_right s (Nat.coprime_two_right.2 hm)
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [pow_zero, pow_one] at hs
    rw [hs]
    exact one_mem _
  have h1 : 1 < 2 ^ s := Nat.one_lt_two_pow hs0.ne'
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
  have key : n ^ (m * u) = n := by
    rw [← Nat.mod_add_div (m * u) (2 ^ s), hu, pow_add, pow_mul, hs, one_pow, mul_one, pow_one]
  rw [← key, pow_mul]
  exact pow_mem hnm u

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434.Cl

public theorem prime_pow_eq_four {ℓ n : ℕ} (hℓ : ℓ.Prime) (h : ℓ ^ n = 4) : ℓ = 2 ∧ n = 2 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have h1 : ℓ ∣ 2 ^ 2 := by
    have : ℓ ∣ ℓ ^ n := dvd_pow_self ℓ hn
    rw [h] at this
    simpa using this
  have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow h1)
  subst hℓ2
  exact ⟨rfl, Nat.pow_right_injective (le_refl 2) (by simpa using h)⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434.Cl

namespace CFSG.Quasithin.E6

public theorem eq_one_of_sq_of_odd {M : Type*} [Monoid M] {δ : M} (hodd : Odd (orderOf δ))
    (h : δ * δ = 1) : δ = 1 := by
  have hd := orderOf_dvd_of_pow_eq_one (show δ ^ 2 = 1 by rw [pow_two]; exact h)
  have h1 : orderOf δ = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
    · exact h1
    · rw [h2] at hodd
      exact absurd hodd (by decide)
  exact orderOf_eq_one_iff.1 h1

end CFSG.Quasithin.E6

namespace CFSG.OddTranspositions.PartFour.ListFive

public theorem eq_of_mem_zpowers_of_ne_one {X : Type} [Group X] {s x : X} (hs : orderOf s = 2)
    (hx : x ∈ Subgroup.zpowers s) (hx1 : x ≠ 1) : x = s := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_mod_orderOf, hs, Nat.cast_ofNat] at hx1 ⊢
  rcases Int.emod_two_eq k with h | h
  · rw [h, zpow_zero] at hx1
    exact absurd rfl hx1
  · rw [h, zpow_one]

end CFSG.OddTranspositions.PartFour.ListFive
