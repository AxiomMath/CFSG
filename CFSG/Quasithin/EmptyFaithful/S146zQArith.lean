module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factors
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.Quasithin

theorem prime_dvd_two_pow_sub_one_ge_seven {m r : ℕ} (hm : Odd m) (hm1 : 1 < m) (hr : r.Prime)
    (hd : r ∣ 2 ^ m - 1) : 7 ≤ r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, rfl⟩ := hm
  have hx : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    omega
  have h3 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h5 := four_pow_mod_five k
  have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  rw [hx] at hd
  interval_cases r
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · omega
  · omega
  · exact absurd hr (by norm_num)
  · omega
  · exact absurd hr (by norm_num)

theorem m_eq_two_of_prime_dvd {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ r : ℕ, r.Prime → r ∣ 2 ^ m - 1 → r = 3) : m = 2 := by
  have hne : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact cartan_three_power hm
    (Nat.eq_prime_pow_of_unique_prime_dvd hne (fun {d} hd hdv => h d hd hdv))

theorem m_eq_four_of_prime_dvd {m : ℕ} (hm : 2 ≤ m) (h5 : 5 ∣ 2 ^ m - 1)
    (h : ∀ r : ℕ, r.Prime → r ∣ 2 ^ m - 1 → r = 3 ∨ r = 5) : m = 4 := by
  obtain ⟨k, rfl⟩ := four_dvd_of_five_dvd_two_pow_sub_one h5
  have hk : 1 ≤ k := by omega
  by_contra hne
  have hk2 : 2 ≤ k := by omega
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  ·
    have h1 := Nat.sub_dvd_pow_sub_pow (2 ^ 8) 1 j
    have hm8 : (2 : ℕ) ^ (4 * k) = (2 ^ 8) ^ j := by
      rw [← pow_mul]; congr 1; omega
    have h17 : 17 ∣ 2 ^ (4 * k) - 1 := by
      rw [hm8]
      have : (17 : ℕ) ∣ 2 ^ 8 - 1 := by norm_num
      simpa using this.trans h1
    rcases h 17 (by norm_num) h17 with e | e <;> omega
  ·
    have hk3 : 2 ≤ 2 ^ k - 1 := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      omega
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show 2 ^ k - 1 ≠ 1 by omega)
    have h1 := Nat.sub_dvd_pow_sub_pow (2 ^ k) 1 4
    have hmk : (2 : ℕ) ^ (4 * k) = (2 ^ k) ^ 4 := by
      rw [← pow_mul]; congr 1; omega
    have hrm : r ∣ 2 ^ (4 * k) - 1 := by
      rw [hmk]
      simpa using hrd.trans h1
    have h7 := prime_dvd_two_pow_sub_one_ge_seven hodd (by omega) hr hrd
    rcases h r hr hrm with e | e <;> omega

end CFSG.Quasithin
