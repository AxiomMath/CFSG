module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Dvd

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Choose.Basic`

Lemmas about notions from `Mathlib.Data.Nat.Choose.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem choose_three_succ (n : ℕ) : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
  rw [Nat.choose_succ_succ' n 2]

theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  have := Nat.choose_succ_succ n 1
  simpa using this

theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [show n.descFactorial 3 = n * (n - 1) * (n - 2) by simp [Nat.descFactorial]; ring] at h
  simpa [Nat.factorial] using h.symm

section

end

end CFSG
