module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Nat.Even`

Lemmas about notions from `Mathlib.Algebra.Group.Nat.Even` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem even_of_five_dvd {f : ℕ} (h5 : 5 ∣ 2 ^ f + 1) : Even f := by
  rcases Nat.even_or_odd f with h | ⟨m, rfl⟩
  · exact h
  · exfalso
    have h4 : ∀ m : ℕ, 4 ^ m % 5 = 1 ∨ 4 ^ m % 5 = 4 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    have h2 : 2 ^ (2 * m + 1) = 4 ^ m * 2 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [h2] at h5
    have := h4 m
    omega

theorem even_of_three_dvd {n : ℕ} (h : 3 ∣ 2 ^ n - 1) : Even n := by
  rcases Nat.even_or_odd n with hn | ⟨k, rfl⟩
  · exact hn
  · exfalso
    have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
    have h0 := Nat.mod_eq_zero_of_dvd h
    generalize 2 ^ (2 * k + 1) = x at hmod h1 h0
    omega

theorem even_of_two_pow_mod_three (k : ℕ) (h : 2 ^ k % 3 = 1) : Even k := by
  rcases Nat.even_or_odd k with hk | ⟨m, rfl⟩
  · exact hk
  · exfalso
    have : 2 ^ (2 * m + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [this] at h
    norm_num at h

theorem even_of_two_pow_mod_three_eq_one {n : ℕ} (h : 2 ^ n % 3 = 1) : Even n := by
  rcases Nat.even_or_odd n with hn | ⟨k, rfl⟩
  · exact hn
  · rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h

theorem even_two_pow {m : ℕ} (hm : 1 ≤ m) : Even (2 ^ m) :=
  (Nat.even_pow).2 ⟨even_two, by omega⟩

theorem not_three_dvd_two_pow_add_one_of_even {n : ℕ} (hn : Even n) : ¬ 3 ∣ 2 ^ n + 1 := by
  obtain ⟨r, rfl⟩ := hn
  have h4 : 2 ^ (r + r) = 4 ^ r := by rw [← two_mul, pow_mul]; norm_num
  have h41 : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [h4]
  omega

theorem three_pow_mod_eight_of_even {f : ℕ} (hf : Even f) : 3 ^ f % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hf
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

theorem two_pow_mod_three_even {n : ℕ} (hn : Even n) : 2 ^ n % 3 = 1 := by
  obtain ⟨r, hr⟩ := hn
  rw [hr, ← two_mul, pow_mul, Nat.pow_mod]
  norm_num

section

theorem even_power_of_even {a m : ℕ} (ha : Even a) (hm : 0 < m) : Even (a ^ m) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨(c + c) ^ k * c, ?_⟩
  rw [pow_succ]
  ring

theorem even_two_pow_pow {f i : ℕ} (hf : 1 ≤ f) (hi : 1 ≤ i) : Even ((2 ^ f) ^ i) :=
  Nat.even_pow.2 ⟨Nat.even_pow.2 ⟨even_two, by omega⟩, by omega⟩

theorem ggNbrLSide_three_dvd_two_pow_sub_one_iff (n : ℕ) : 3 ∣ 2 ^ n - 1 ↔ Even n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · have h4 : (2 : ℕ) ^ (m + 2) = 4 * 2 ^ m := by
        rw [pow_add, pow_two]
        ring
      have hle : 1 ≤ 2 ^ m := by simpa using Nat.one_le_pow' m 1
      have hsub : 4 * 2 ^ m - 1 = 4 * (2 ^ m - 1) + 3 := by omega
      have hrec : (3 ∣ 2 ^ (m + 2) - 1) ↔ (3 ∣ 2 ^ m - 1) := by
        rw [h4, hsub, Nat.dvd_add_self_right]
        constructor
        · intro hd
          exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (by norm_num)
        · intro hd
          exact dvd_mul_of_dvd_right hd 4
      rw [hrec, ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩

theorem ltrsm6_two_pow_mod_three (f : ℕ) : 2 ^ f % 3 = if Even f then 1 else 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' f
  · rw [ite_eq_left (even_two_mul k), pow_mul, Nat.pow_mod]
    norm_num
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), pow_succ, pow_mul,
      Nat.mul_mod, Nat.pow_mod]
    norm_num

end

end CFSG
