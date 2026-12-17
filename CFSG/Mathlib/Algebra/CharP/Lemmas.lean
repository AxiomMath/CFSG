module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharP.Lemmas`

Lemmas about notions from `Mathlib.Algebra.CharP.Lemmas` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped commutatorElement
variable {K : Type} [Field K]

set_option linter.unusedSectionVars false in
theorem zpow_ne_one_of_abs_le_two [CharP K 2] {u : Kˣ} (hu : u ≠ 1) {m : ℤ}
    (hm0 : m ≠ 0) (hm : |m| ≤ 2) : u ^ m ≠ 1 := by
  have h2 : u ^ (2 : ℤ) ≠ 1 := by
    intro h
    apply hu
    have h' : ((u : K)) ^ 2 = 1 := by
      have := congrArg Units.val h
      simpa using this
    have h3 : ((u : K) - 1) ^ 2 = 0 := by
      linear_combination h' + (1 - (u : K)) * (CharP.cast_eq_zero K 2)
    exact Units.ext (by simpa [sub_eq_zero] using h3)
  have h1 : u ^ (1 : ℤ) ≠ 1 := by rwa [zpow_one]
  rw [abs_le] at hm
  have : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact h1
  · rw [zpow_neg, ne_eq, inv_eq_one]; exact h1
  · exact h2
  · rw [zpow_neg, ne_eq, inv_eq_one]; exact h2

end

section

theorem cast_one_of_abs {K : Type} [Field K] [CharP K 2] {z : ℤ} (h : |z| = 1) :
    (z : K) = 1 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 h with rfl | rfl <;> simp [CharTwo.neg_eq]

theorem cast_zero_of_abs {K : Type} [Field K] [CharP K 2] {z : ℤ} (h : |z| = 2) :
    (z : K) = 0 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).1 h with rfl | rfl <;> simp [CharTwo.two_eq_zero]

end

end CFSG
