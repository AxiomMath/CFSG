module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
import CFSG.Mathlib.Algebra.Group.Int.Defs
import CFSG.Mathlib.RingTheory.Coprime.Basic

public section

namespace CFSG.CGT.Stroth77.Stroth34Arith

theorem sq_cases' {j : ℕ} {y : ℤ} (h : (2 : ℤ) ^ (j + 2) ∣ y ^ 2 - 1) :
    (2 : ℤ) ^ (j + 2) ∣ y - 1 ∨ (2 : ℤ) ^ (j + 2) ∣ y + 1 ∨
      (2 : ℤ) ^ (j + 2) ∣ y - (1 + 2 ^ (j + 1)) ∨ (2 : ℤ) ^ (j + 2) ∣ y - (-1 + 2 ^ (j + 1)) := by
  have hp : (2 : ℤ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  rcases sq_cases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · left; exact ⟨l, by rw [hp]; linear_combination hk⟩
    · right; right; left; exact ⟨l, by rw [hp]; linear_combination hk⟩
  · rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · right; left; exact ⟨l, by rw [hp]; linear_combination hk⟩
    · right; right; right; exact ⟨l, by rw [hp]; linear_combination hk⟩

theorem sq_eq_one_add_cases {j : ℕ} (_hj : 1 ≤ j) {y : ℤ} (hy4 : (4 : ℤ) ∣ y - 1)
    (h : (2 : ℤ) ^ (j + 2) ∣ y ^ 2 - (1 + 2 ^ (j + 1))) :
    (2 : ℤ) ^ (j + 1) ∣ y - (1 + 2 ^ j) := by
  obtain ⟨a, ha⟩ := hy4
  have e1 : y ^ 2 - (1 + 2 ^ (j + 1)) = 2 * (4 * a * (2 * a + 1) - 2 ^ j) := by
    rw [show y = 4 * a + 1 by linear_combination ha]; ring
  rw [e1, pow_succ'] at h
  have h' : (2 : ℤ) ^ (j + 1) ∣ 4 * a * (2 * a + 1) - 2 ^ j :=
    (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h
  have hco := isCoprime_two_pow_of_odd (⟨a, rfl⟩ : Odd (2 * a + 1)) (j + 1)
  have key : (2 : ℤ) ^ (j + 1) ∣ (4 * a - 2 ^ j) * (2 * a + 1) := by
    have : (4 * a - 2 ^ j) * (2 * a + 1) = (4 * a * (2 * a + 1) - 2 ^ j) - 2 ^ j * (2 * a) := by
      ring
    rw [this]
    refine dvd_sub h' ?_
    rw [pow_succ]
    exact mul_dvd_mul_left _ (dvd_mul_right 2 a)
  have := hco.dvd_of_dvd_mul_right key
  rw [show y - (1 + 2 ^ j) = 4 * a - 2 ^ j by linear_combination ha]
  exact this

end CFSG.CGT.Stroth77.Stroth34Arith
