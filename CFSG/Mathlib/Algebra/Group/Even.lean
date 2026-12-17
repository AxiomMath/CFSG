module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.RingNF
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Gcd
public import Init.Data.Zero
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Even`

Lemmas about notions from `Mathlib.Algebra.Group.Even` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem four_le_mul_self_of_even {a : ℤ} (ha : Even a) (hne : a ≠ 0) : 4 ≤ a * a := by
  obtain ⟨k, rfl⟩ := ha
  have hk : k ≠ 0 := by
    rintro rfl
    exact hne (by ring)
  rcases lt_or_gt_of_ne hk with h | h <;> nlinarith

theorem two_le_of_even {m : ℕ} (hm : 0 < m) (he : Even m) : 2 ≤ m := by
  obtain ⟨r, hr⟩ := he
  omega

section

theorem gcd_two_sub_one_of_even {q : ℕ} (hq : Even q) (h1 : 1 ≤ q) :
    Nat.gcd 2 (q - 1) = 1 :=
  Nat.coprime_two_left.mpr (Nat.Even.sub_odd h1 hq odd_one)

theorem not_even_three : ¬ Even 3 := by decide

theorem pow_eq_one_of_even_of_mul_self {A : Type*} [Monoid A] {x : A}
    (hx : x * x = 1) {n : ℕ} (hn : Even n) : x ^ n = 1 := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
  rw [pow_mul, pow_two, hx, one_pow]

end

end CFSG
