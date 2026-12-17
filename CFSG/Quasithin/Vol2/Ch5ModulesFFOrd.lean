module

public import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Data.List.SplitLengths
import CFSG.Shared.Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace CFSG.Quasithin.H13

open CFSG.Assembly.LowTwoRank

theorem l2Order_lt_succ (n : ℕ) :
    2 ^ n * ((2 ^ n) ^ 2 - 1) < 2 ^ (n + 1) * ((2 ^ (n + 1)) ^ 2 - 1) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ (2 ^ (n + 1)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  rw [e] at h3 ⊢
  zify [h2, h3]
  nlinarith

theorem le_seven_of_l2Order_lt {n c : ℕ} (h : 2 ^ n * ((2 ^ n) ^ 2 - 1) = c)
    (hc : c < 16776960) : n ≤ 7 := by
  by_contra hn
  have h8 : 2 ^ 8 * ((2 ^ 8) ^ 2 - 1) ≤ 2 ^ n * ((2 ^ n) ^ 2 - 1) :=
    l2Order_strictMono.monotone (by omega)
  norm_num at h8
  omega

theorem l2Order_ne_sl3 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (2 ^ m) ^ 3 * ((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1) ≠ 2 ^ n * ((2 ^ n) ^ 2 - 1) := by
  intro h
  have hodd : Odd (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1)) :=
    (odd_pow_sub_one_two_pow hm (by norm_num)).mul (odd_pow_sub_one_two_pow hm (by norm_num))
  have h' : 2 ^ (3 * m) * (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1)) =
      2 ^ n * ((2 ^ n) ^ 2 - 1) := by
    rw [← h, mul_comm 3 m, pow_mul, mul_assoc]
  obtain ⟨h1, h2⟩ := two_pow_mul_odd_eq hodd (odd_pow_sub_one_two_pow hn (by norm_num)) h'
  rw [← h1, mul_comm 3 m, pow_mul] at h2
  set q := 2 ^ m with hq
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have e1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e2 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e3 : 1 ≤ (q ^ 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [e1, e2, e3] at h2
  nlinarith [h2]

theorem l2Order_ne_sp4 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (2 ^ m) ^ (2 ^ 2) * ∏ j ∈ Finset.Icc 1 2, ((2 ^ m) ^ (2 * j) - 1) ≠
      2 ^ n * ((2 ^ n) ^ 2 - 1) := by
  intro h
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hI, Finset.prod_pair (by norm_num)] at h
  norm_num at h
  have hodd : Odd (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 4 - 1)) :=
    (odd_pow_sub_one_two_pow hm (by norm_num)).mul (odd_pow_sub_one_two_pow hm (by norm_num))
  have h' : 2 ^ (4 * m) * (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 4 - 1)) =
      2 ^ n * ((2 ^ n) ^ 2 - 1) := by
    rw [← h, mul_comm 4 m, pow_mul]
  obtain ⟨h1, h2⟩ := two_pow_mul_odd_eq hodd (odd_pow_sub_one_two_pow hn (by norm_num)) h'
  rw [← h1, mul_comm 4 m, pow_mul] at h2
  set q := 2 ^ m with hq
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have e1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e2 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e3 : 1 ≤ (q ^ 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [e1, e2, e3] at h2
  nlinarith [h2]

end CFSG.Quasithin.H13
