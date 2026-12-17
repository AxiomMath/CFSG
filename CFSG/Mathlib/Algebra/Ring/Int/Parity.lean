module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Int.Parity`

Lemmas about notions from `Mathlib.Algebra.Ring.Int.Parity` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_one_or_neg_one_of_odd {u : ℤ} (hu : Odd u) (h : u * u < 9) : u = 1 ∨ u = -1 := by
  obtain ⟨m, rfl⟩ := hu
  have h1 : -2 < m := by nlinarith
  have h2 : m < 1 := by nlinarith
  omega

theorem invol_zpow {H : Type*} [Group H] {a : H} (ha : a * a = 1) (m : ℤ) :
    (Even m → a ^ m = 1) ∧ (Odd m → a ^ m = a) := by
  have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ha]
  constructor
  · rintro ⟨c, rfl⟩
    rw [← two_mul, zpow_mul, h2, one_zpow]
  · rintro ⟨c, rfl⟩
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem one_le_mul_self_of_odd {x : ℤ} (hx : Odd x) : 1 ≤ x * x := by
  obtain ⟨t, rfl⟩ := hx
  rcases le_or_gt 0 t with h | h <;> nlinarith

end CFSG
