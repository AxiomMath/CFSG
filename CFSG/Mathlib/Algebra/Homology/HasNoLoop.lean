module

public import Mathlib.Computability.Reduce
public import Mathlib.Tactic.Ring.RingNF
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo

/-!
# Supplementary lemmas for `Mathlib.Algebra.Homology.HasNoLoop`

Lemmas about notions from `Mathlib.Algebra.Homology.HasNoLoop` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ivk93w_toNat_five (q : ℕ) : (((q : ℕ) : ℤ) ^ 5 - (-1) ^ 5).toNat = q ^ 5 + 1 := by
  have : (((q : ℕ) : ℤ) ^ 5 - (-1) ^ 5) = ((q ^ 5 + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [this, Int.toNat_natCast]

theorem natCast_pow_add_one_toNat (q i : ℕ) :
    ((q : ℤ) ^ i + 1).toNat = q ^ i + 1 := by
  exact_mod_cast Int.toNat_natCast (q ^ i + 1)

theorem natCast_pow_toNat (q i : ℕ) : ((q : ℤ) ^ i).toNat = q ^ i := by
  rw [← Nat.cast_pow, Int.toNat_natCast]

theorem toNat_cube_sub (q : ℕ) : ((q : ℤ) ^ 3 - (-1 : ℤ) ^ 3).toNat = q ^ 3 + 1 := by
  have : ((q : ℤ) ^ 3 - (-1 : ℤ) ^ 3) = ((q ^ 3 + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [this, Int.toNat_natCast]

theorem toNat_fourth_sub (q : ℕ) (hq : 1 ≤ q) : ((q : ℤ) ^ 4 - (-1 : ℤ) ^ 4).toNat = q ^ 4 - 1 := by
  have h : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hq
  have : ((q : ℤ) ^ 4 - (-1 : ℤ) ^ 4) = ((q ^ 4 - 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h]; ring
  rw [this, Int.toNat_natCast]

theorem toNat_sq (q : ℕ) :
    (((q : ℤ) ^ 2 - (-1 : ℤ) ^ 2).toNat) = q ^ 2 - 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num
  · have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    have h : ((q : ℤ) ^ 2 - (-1 : ℤ) ^ 2) = ((q ^ 2 - 1 : ℕ) : ℤ) := by
      push_cast [this]
      ring
    rw [h, Int.toNat_natCast]

theorem toNat_sq_sub (q : ℕ) (hq : 1 ≤ q) : ((q : ℤ) ^ 2 - (-1 : ℤ) ^ 2).toNat = q ^ 2 - 1 := by
  have h : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have : ((q : ℤ) ^ 2 - (-1 : ℤ) ^ 2) = ((q ^ 2 - 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h]; ring
  rw [this, Int.toNat_natCast]

section

theorem cast_add_two_pow_sub_one (p j : ℕ) :
    (((p + 2) ^ j - 1 : ℕ) : ℤ) = ((p : ℤ) + 2) ^ j - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  push_cast
  ring

theorem cast_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    ((q ^ d - 1 : ℕ) : ℤ) = (q : ℤ) ^ d - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  ring

theorem toNat_sq_sub_neg_one {q : ℕ} (hq : 1 ≤ q) :
    (((q : ℤ) ^ 2 - (-1) ^ 2).toNat) = q ^ 2 - 1 := by
  have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  rw [show ((-1 : ℤ)) ^ 2 = 1 by norm_num, show ((q : ℤ) ^ 2 - 1) = ((q ^ 2 - 1 : ℕ) : ℤ) by
    push_cast [this]; ring, Int.toNat_natCast]

end

end CFSG
