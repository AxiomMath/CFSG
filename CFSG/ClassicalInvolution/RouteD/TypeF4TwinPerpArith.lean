module

public import CFSG.ClassicalInvolution.RouteD.TypeTwistedE6PerpOrthArith
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Shared.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.ClassicalInvolution.RouteD.NonClassical

@[expose] def f4Core (q : ℕ) : ℕ := q ^ 2 * (q ^ 2 + 1)

section Families

variable {p f q : ℕ}

theorem f4Core_mul_o4Val_ne_zero (hq5 : 5 ≤ q) : f4Core q * o4Val q ≠ 0 := by
  have h1 : 1 ≤ q := by omega
  have h2 : 1 < q ^ 2 := by nlinarith
  unfold f4Core o4Val
  refine mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) ?_
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by positivity)) ?_
  omega

theorem f4_core_coprime (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ q) (hq1 : 1 ≤ q) :
    ¬ p ∣ (q ^ 2 + 1) * ((q ^ 2 - 1) * (q + 1) * ((q - 1) * 2)) := by
  have a1 : ¬ p ∣ q ^ 2 + 1 := not_dvd_add_one hp (pow_dvd_aux hpq (by norm_num))
  have a3 : ¬ p ∣ q ^ 2 - 1 :=
    not_dvd_sub_one hp (pow_dvd_aux hpq (by norm_num)) (Nat.one_le_pow _ _ hq1)
  have a4 : ¬ p ∣ q + 1 := not_dvd_add_one hp hpq
  have a5 : ¬ p ∣ q - 1 := not_dvd_sub_one hp hpq hq1
  have a6 : ¬ p ∣ 2 := not_dvd_two hp hp2
  exact Nat.Prime.not_dvd_mul hp a1 (Nat.Prime.not_dvd_mul hp (Nat.Prime.not_dvd_mul hp a3 a4) (Nat.Prime.not_dvd_mul hp a5 a6))

theorem f4Core_mul_o4Val_eq (hqdef : q = p ^ f) :
    f4Core q * o4Val q =
      ((q ^ 2 + 1) * ((q ^ 2 - 1) * (q + 1) * ((q - 1) * 2))) * p ^ (f * 4) := by
  rw [pow_mul, ← hqdef]
  unfold f4Core o4Val
  ring

theorem f4_plus_impossible (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) (hqdef : q = p ^ f)
    (hq5 : 5 ≤ q) {j : ℕ}
    (h : f4Core q * o4Val q =
      2 * (((q ^ (j + 1 + 1) - 1) * (q ^ (j + 1) + 1)) * q ^ (2 * (j + 1)) *
        (((q ^ (j + 1) - 1) * (q ^ j + 1)) * q ^ (2 * j)))) : False := by
  have hpq : p ∣ q := dvd_of_eq_pow hf hqdef
  have hq1 : 1 ≤ q := by omega
  have hR : 2 * (((q ^ (j + 1 + 1) - 1) * (q ^ (j + 1) + 1)) * q ^ (2 * (j + 1)) *
        (((q ^ (j + 1) - 1) * (q ^ j + 1)) * q ^ (2 * j))) =
      (2 * ((q ^ (j + 1 + 1) - 1) * (q ^ (j + 1) + 1) * ((q ^ (j + 1) - 1) * (q ^ j + 1)))) *
        p ^ (f * (4 * j + 2)) := by
    have e : p ^ (f * (4 * j + 2)) = q ^ (4 * j + 2) := by rw [pow_mul, ← hqdef]
    rw [e]
    ring
  have hU₂ : ¬ p ∣ 2 * ((q ^ (j + 1 + 1) - 1) * (q ^ (j + 1) + 1) *
      ((q ^ (j + 1) - 1) * (q ^ j + 1))) :=
    Nat.Prime.not_dvd_mul hp (not_dvd_two hp hp2) (Nat.Prime.not_dvd_mul hp
      (Nat.Prime.not_dvd_mul hp (pow_sub_one_coprime hp hpq hq1 (by omega))
        (pow_add_one_coprime hp hp2 hpq _))
      (Nat.Prime.not_dvd_mul hp (pow_sub_one_coprime hp hpq hq1 (by omega))
        (pow_add_one_coprime hp hp2 hpq _)))
  have hx := pow_eq_of_mul_eq hp (f4_core_coprime hp hp2 hpq hq1) hU₂
    ((f4Core_mul_o4Val_eq hqdef).symm.trans (h.trans hR))
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hx
  omega

theorem f4_minus_impossible (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) (hqdef : q = p ^ f)
    (hq5 : 5 ≤ q) {j : ℕ}
    (h : f4Core q * o4Val q =
      2 * (((q ^ (j + 1 + 1 + 1) + 1) * (q ^ (j + 1 + 1) - 1)) * q ^ (2 * (j + 1 + 1)) *
        (((q ^ (j + 1 + 1) + 1) * (q ^ (j + 1) - 1)) * q ^ (2 * (j + 1))))) : False := by
  have hpq : p ∣ q := dvd_of_eq_pow hf hqdef
  have hq1 : 1 ≤ q := by omega
  have hR : 2 * (((q ^ (j + 1 + 1 + 1) + 1) * (q ^ (j + 1 + 1) - 1)) * q ^ (2 * (j + 1 + 1)) *
        (((q ^ (j + 1 + 1) + 1) * (q ^ (j + 1) - 1)) * q ^ (2 * (j + 1)))) =
      (2 * ((q ^ (j + 1 + 1 + 1) + 1) * (q ^ (j + 1 + 1) - 1) *
        ((q ^ (j + 1 + 1) + 1) * (q ^ (j + 1) - 1)))) * p ^ (f * (4 * j + 6)) := by
    have e : p ^ (f * (4 * j + 6)) = q ^ (4 * j + 6) := by rw [pow_mul, ← hqdef]
    rw [e]
    ring
  have hU₂ : ¬ p ∣ 2 * ((q ^ (j + 1 + 1 + 1) + 1) * (q ^ (j + 1 + 1) - 1) *
      ((q ^ (j + 1 + 1) + 1) * (q ^ (j + 1) - 1))) :=
    Nat.Prime.not_dvd_mul hp (not_dvd_two hp hp2) (Nat.Prime.not_dvd_mul hp
      (Nat.Prime.not_dvd_mul hp (pow_add_one_coprime hp hp2 hpq _)
        (pow_sub_one_coprime hp hpq hq1 (by omega)))
      (Nat.Prime.not_dvd_mul hp (pow_add_one_coprime hp hp2 hpq _)
        (pow_sub_one_coprime hp hpq hq1 (by omega))))
  have hx := pow_eq_of_mul_eq hp (f4_core_coprime hp hp2 hpq hq1) hU₂
    ((f4Core_mul_o4Val_eq hqdef).symm.trans (h.trans hR))
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hx
  omega

theorem f4_odd_eq (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) (hqdef : q = p ^ f)
    (hq5 : 5 ≤ q) {j : ℕ}
    (h : f4Core q * o4Val q =
      2 * ((q ^ (2 * (j + 1 + 1)) - 1) * q ^ (2 * (j + 1) + 1) *
        ((q ^ (2 * (j + 1)) - 1) * q ^ (2 * j + 1)))) : j = 0 := by
  have hpq : p ∣ q := dvd_of_eq_pow hf hqdef
  have hq1 : 1 ≤ q := by omega
  have hR : 2 * ((q ^ (2 * (j + 1 + 1)) - 1) * q ^ (2 * (j + 1) + 1) *
        ((q ^ (2 * (j + 1)) - 1) * q ^ (2 * j + 1))) =
      (2 * ((q ^ (2 * (j + 1 + 1)) - 1) * (q ^ (2 * (j + 1)) - 1))) * p ^ (f * (4 * j + 4)) := by
    have e : p ^ (f * (4 * j + 4)) = q ^ (4 * j + 4) := by rw [pow_mul, ← hqdef]
    rw [e]
    ring
  have hU₂ : ¬ p ∣ 2 * ((q ^ (2 * (j + 1 + 1)) - 1) * (q ^ (2 * (j + 1)) - 1)) :=
    Nat.Prime.not_dvd_mul hp (not_dvd_two hp hp2) (Nat.Prime.not_dvd_mul hp
      (pow_sub_one_coprime hp hpq hq1 (by omega)) (pow_sub_one_coprime hp hpq hq1 (by omega)))
  have hx := pow_eq_of_mul_eq hp (f4_core_coprime hp hp2 hpq hq1) hU₂
    ((f4Core_mul_o4Val_eq hqdef).symm.trans (h.trans hR))
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hx
  omega

end Families

end CFSG.ClassicalInvolution.RouteD.NonClassical
