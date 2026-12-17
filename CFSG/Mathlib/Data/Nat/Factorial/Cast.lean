module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Multiplicity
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
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Factorial.Cast`

Lemmas about notions from `Mathlib.Data.Nat.Factorial.Cast` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Nat in
theorem ggTwo_pow_lt_factorial {M : ℕ} (hM : 13 ≤ M) : 2 ^ (3 * M + 1) < (M + 2)! := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ M hM ih =>
    calc 2 ^ (3 * (M + 1) + 1) = 2 ^ (3 * M + 1) * 8 := by ring
      _ < (M + 2)! * 8 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
      _ ≤ (M + 2)! * (M + 2 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (M + 1 + 2)! := by
        rw [mul_comm]
        exact (Nat.factorial_succ (M + 2)).symm

theorem two_pow_not_dvd_factorial {n : ℕ} (hn : n ≠ 0) : ¬ 2 ^ n ∣ n.factorial := by
  intro h
  have h1 := pow_dvd_iff_le_emultiplicity.mp h
  have h2 := Nat.emultiplicity_two_factorial_lt hn
  exact absurd h2 (not_lt.mpr h1)

section

theorem false_of_factorial {n N : ℕ} (hn4 : n % 4 = 1) (hn7 : 7 ≤ n)
    (hN : N = n.factorial / 2) (h10 : 2 ^ 10 ∣ N) (h11 : ¬ 2 ^ 11 ∣ N) : False := by
  by_cases h16 : 16 ≤ n
  · apply h11
    obtain ⟨k, hk⟩ := (show 2 ^ 12 ∣ Nat.factorial 16 by decide).trans
      (Nat.factorial_dvd_factorial h16)
    rw [hN, hk, show 2 ^ 12 * k = 2 * (2 ^ 11 * k) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    exact Dvd.intro k rfl
  · have hlt : n < 16 := by omega
    subst hN
    interval_cases n <;> first | omega | (revert h10; decide)

open scoped Nat in
theorem two_pow_lt_factorial {m : ℕ} (hm : 15 ≤ m) : 2 ^ (3 * m - 5) < m ! := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 3 * (m + 1) - 5 = (3 * m - 5) + 3 := by omega
    rw [h1, pow_add, Nat.factorial_succ]
    have h2 : 2 ^ 3 ≤ m + 1 := by omega
    calc 2 ^ (3 * m - 5) * 2 ^ 3 < m ! * 2 ^ 3 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
      _ ≤ m ! * (m + 1) := Nat.mul_le_mul_left _ h2
      _ = (m + 1) * m ! := Nat.mul_comm _ _

end

end CFSG
