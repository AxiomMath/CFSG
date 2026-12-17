module
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.UInt.BasicAux
public import Init.Data.UInt.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo


/-!
# Supplementary lemmas for `Init.Data.UInt.BasicAux`

Lemmas about notions from `Init.Data.UInt.BasicAux` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem testBit_toNat_ge (w : UInt64) {i : Nat} (hi : 64 ≤ i) : w.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt w)
    (Nat.pow_le_pow_right (by omega) hi))

section

theorem uint64_eq_of_testBit {a b : UInt64} (h : ∀ i < 64, a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega)
      (by omega))), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right
      (by omega) (by omega)))]

end

end CFSG
