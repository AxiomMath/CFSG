module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.IntervalCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Factorial.Basic`

Lemmas about notions from `Mathlib.Data.Nat.Factorial.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem dvd_card_alt {m : ℕ} (hm : 7 ≤ m) : 2520 ∣ m.factorial / 2 := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hm
  rw [hk, show (7 : ℕ).factorial = 2 * 2520 by decide, mul_assoc,
    Nat.mul_div_cancel_left _ two_pos]
  exact dvd_mul_right _ _

theorem factorial_div_two_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.factorial / 2 = b.factorial / 2) : a = b := by
  have h2 : a.factorial = b.factorial :=
    (Nat.div_left_inj (Nat.dvd_factorial (by norm_num) ha) (Nat.dvd_factorial (by norm_num) hb)).1 h
  exact (Nat.factorial_inj (by omega)).1 h2

theorem factorial_div_two_ne_aux {n₀ N : ℕ} (h1 : n₀.factorial / 2 < N)
    (h2 : N < (n₀ + 1).factorial / 2) (n : ℕ) : n.factorial / 2 ≠ N := by
  intro h
  rcases Nat.lt_or_ge n₀ n with hn | hn
  · have : (n₀ + 1).factorial ≤ n.factorial := Nat.factorial_le hn
    have : (n₀ + 1).factorial / 2 ≤ n.factorial / 2 := Nat.div_le_div_right this
    omega
  · have : n.factorial ≤ n₀.factorial := Nat.factorial_le hn
    have : n.factorial / 2 ≤ n₀.factorial / 2 := Nat.div_le_div_right this
    omega

theorem factorial_div_two_ne_e62 (k : ℕ) : k.factorial / 2 ≠ 76532479683774853939200 := by
  intro h
  by_cases hk : k < 23
  · interval_cases k <;> simp [Nat.factorial] at h
  · have h23 : 23 ∣ k.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have h2 : 2 ∣ k.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have h3 : k.factorial = 2 * (k.factorial / 2) := (Nat.mul_div_cancel' h2).symm
    rw [h] at h3
    rw [h3] at h23
    revert h23
    decide +kernel

theorem factorial_half_dvd {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    k.factorial / 2 ∣ m.factorial / 2 := by
  obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial hkm
  obtain ⟨u, hu⟩ := Nat.dvd_factorial (by norm_num : 0 < 2) hk
  refine ⟨t, ?_⟩
  rw [ht, hu, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]

theorem lookup_dvd_factorial_div_two_ten {m : ℕ} (hm : 10 ≤ m) : 1814400 ∣ m.factorial / 2 := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hm
  rw [hk, show Nat.factorial 10 = 2 * 1814400 by decide, mul_assoc,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  exact dvd_mul_right _ _

theorem three_dvd_factorial_div_two {k : ℕ} (hk : 3 ≤ k) : 3 ∣ k.factorial / 2 :=
  Nat.dvd_div_of_mul_dvd ((show 3 * 2 ∣ Nat.factorial 3 by decide).trans
    (Nat.factorial_dvd_factorial hk))

section

theorem burnsideC1h_five_le_of_dvd_factorial {k : ℕ} (h : 60 ∣ k.factorial) : 5 ≤ k := by
  by_contra hk
  have : k ≤ 4 := by omega
  interval_cases k <;> simp [Nat.factorial] at h

theorem eq_eight_of_factorial {n : ℕ} (hn : 5 ≤ n) (h : n.factorial = 40320) : n = 8 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : n.factorial ≤ 5040 := by
      have := Nat.factorial_le (show n ≤ 7 by omega)
      norm_num at this
      exact this
    omega
  · have hle : 362880 ≤ n.factorial := by
      have := Nat.factorial_le (show 9 ≤ n by omega)
      norm_num at this
      exact this
    omega

theorem eq_eight_of_factorial_div_two {n : ℕ} (h : n.factorial / 2 = 20160) : n = 8 := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp_all [Nat.factorial]
  · have h1 := Nat.factorial_le hn
    have h9 : Nat.factorial 9 = 362880 := by decide
    omega

theorem factorial_dvd_24 {k : ℕ} (hk : k ≤ 4) : k.factorial ∣ 24 := by
  interval_cases k <;> decide

theorem five_dvd_factorial_div_two {m : ℕ} (hm : 5 ≤ m) : 5 ∣ m.factorial / 2 :=
  Nat.dvd_div_of_mul_dvd ((show 5 * 2 ∣ Nat.factorial 5 by decide).trans
    (Nat.factorial_dvd_factorial hm))

end

end CFSG
