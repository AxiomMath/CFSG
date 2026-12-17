module

public import Mathlib.Tactic.NoncommRing
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Nat`

Lemmas about notions from `Mathlib.Algebra.Ring.Nat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem sub_one_pow_two_pow {R : Type*} [Ring R] (h2 : (2 : R) = 0) (x : R)
    (k : ℕ) : (x - 1) ^ 2 ^ k = x ^ 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : ∀ y : R, (y - 1) ^ 2 = y ^ 2 - 1 := fun y => by
      have : (y - 1) ^ 2 = y ^ 2 - 1 - 2 * (y - 1) := by noncomm_ring
      rw [this, h2, zero_mul, sub_zero]
    rw [pow_succ, pow_mul, pow_mul, ih, hsq]

section

section

variable {R : Type*} [Ring R]

theorem add_pow_two_pow_of_commute (h2R : ∀ x : R, x + x = 0) {x y : R}
    (hxy : Commute x y) (n : ℕ) : (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hab : Commute (x ^ (2 ^ n)) (y ^ (2 ^ n)) := hxy.pow_pow _ _
    have e3 : x ^ (2 ^ n) * y ^ (2 ^ n) + y ^ (2 ^ n) * x ^ (2 ^ n) = 0 := by
      rw [← hab.eq]
      exact h2R _
    calc (x + y) ^ (2 ^ (n + 1)) = ((x + y) ^ (2 ^ n)) ^ 2 := by
          rw [pow_succ 2 n, pow_mul]
      _ = (x ^ (2 ^ n) + y ^ (2 ^ n)) * (x ^ (2 ^ n) + y ^ (2 ^ n)) := by
          rw [ih, _root_.sq]
      _ = x ^ (2 ^ n) * x ^ (2 ^ n) + (x ^ (2 ^ n) * y ^ (2 ^ n) + y ^ (2 ^ n) * x ^ (2 ^ n)) +
            y ^ (2 ^ n) * y ^ (2 ^ n) := by noncomm_ring
      _ = (x ^ (2 ^ n)) ^ 2 + (y ^ (2 ^ n)) ^ 2 := by
          rw [e3, add_zero, _root_.sq, _root_.sq]
      _ = x ^ (2 ^ (n + 1)) + y ^ (2 ^ (n + 1)) := by
          rw [← pow_mul, ← pow_mul, ← pow_succ 2 n]

end

end

end CFSG
