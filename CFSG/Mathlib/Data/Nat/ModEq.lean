module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.IntervalCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.ModEq`

Lemmas about notions from `Mathlib.Data.Nat.ModEq` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_one_or_sixteen {n : ℕ} (h : n ∣ 16) (h5 : n ≡ 1 [MOD 5]) : n = 1 ∨ n = 16 := by
  have hle : n ≤ 16 := Nat.le_of_dvd (by norm_num) h
  interval_cases n <;> simp_all [Nat.ModEq]

theorem even_of_two_pow_modEq_one {d : ℕ} (h : 2 ^ d ≡ 1 [MOD 3]) : Even d := by
  rcases Nat.even_or_odd d with he | ⟨a, rfl⟩
  · exact he
  · exfalso
    have h2 : 2 ^ (2 * a + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h1 : 2 ^ (2 * a + 1) % 3 = 1 % 3 := h
    omega

theorem scalarCyc_pow_eq_of_modEq {R : Type*} [Monoid R] {w : R} {M k l : ℕ} (hw : w ^ M = 1)
    (h : k ≡ l [MOD M]) : w ^ k = w ^ l := by
  rw [← Nat.mod_add_div k M, ← Nat.mod_add_div l M, pow_add, pow_add, pow_mul, pow_mul, hw,
    one_pow, one_pow, show k % M = l % M from h]

section

theorem four_dvd_of_two_pow_modEq_one {n : ℕ} (h : 2 ^ n ≡ 1 [MOD 5]) : 4 ∣ n := by
  have hz : (2 : ZMod 5) ^ n = 1 := by
    have h' : ((2 ^ n : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h
    simpa [Nat.cast_pow] using h'
  have hord : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hz
  rwa [hord] at hdvd

lemma lemma6_modEq_eq_of_pos_of_le
    {m x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxle : x ≤ m) (hyle : y ≤ m)
    (hmod : Nat.ModEq m x y) :
    x = y := by
  rcases hxle.eq_or_lt with hxEq | hxlt
  · rcases hyle.eq_or_lt with hyEq | hylt
    · exact hxEq.trans hyEq.symm
    · rw [hxEq] at hmod
      change m % m = y % m at hmod
      rw [Nat.mod_self, Nat.mod_eq_of_lt hylt] at hmod
      omega
  · rcases hyle.eq_or_lt with hyEq | hylt
    · rw [hyEq] at hmod
      change x % m = m % m at hmod
      rw [Nat.mod_self, Nat.mod_eq_of_lt hxlt] at hmod
      omega
    · exact hmod.eq_of_lt_of_lt hxlt hylt

lemma s16e_e9_two_pow_even (k : ℕ) : (2 : ℕ) ^ (2 * k) ≡ 1 [MOD 3] := by
  induction k with
  | zero => exact Nat.ModEq.refl 1
  | succ k ih =>
    have h : (2 : ℕ) ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      norm_num
    rw [h]
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    exact ih.mul h4

lemma two_pow_two_mul_add_one_mod_three (k : ℕ) :
    2 ^ (2 * k + 1) ≡ 2 [MOD 3] := by
  have h : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [h]
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have h4k : 4 ^ k ≡ 1 ^ k [MOD 3] := h4.pow k
  simpa using (Nat.ModEq.mul_left 2 h4k)

end

end CFSG
