module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Prime.Basic`

Lemmas about notions from `Mathlib.Data.Nat.Prime.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem seven_le_of_prime_dvd_two_pow_sub_one {n r : ℕ} (hn : Odd n) (hr : r.Prime) (hrn : r ∣ 2 ^ n - 1) : 7 ≤ r := by
  obtain ⟨k, rfl⟩ := hn
  have e : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul, mul_comm]
    norm_num
  have h3 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h5 : 4 ^ k % 5 = 1 ∨ 4 ^ k % 5 = 4 := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    · right
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
  have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  rw [e] at hrn
  by_contra h
  have hr2 := hr.two_le
  interval_cases r
  · omega
  · omega
  · norm_num at hr
  · omega
  · norm_num at hr

theorem three_le_of_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have := hp.two_le
  obtain ⟨k, hk⟩ := hodd
  omega

end CFSG
