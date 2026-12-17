module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq

namespace CFSG

public theorem xor_one_even (j : ℕ) : (2 * j) ^^^ 1 = 2 * j + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  rcases i with _ | i
  · simp [Nat.testBit_zero]
  · simp [Nat.testBit_succ, Nat.mul_add_div (by norm_num : 0 < 2)]

end CFSG

namespace CFSG.StandardType

public theorem l02qu6_odd_card_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Odd ((2 ^ m) ^ 2 - 1) := by
  have hm0 : m ≠ 0 := by omega
  have h2m : Even (2 ^ m) := Even.pow_of_ne_zero even_two hm0
  have hsq : Even ((2 ^ m) ^ 2) := by rw [pow_two]; exact h2m.mul_right (2 ^ m)
  have h1 : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow 2 (2 ^ m) (pow_pos (by norm_num) m)
  exact Nat.Even.sub_odd h1 hsq odd_one

end CFSG.StandardType

namespace CFSG

public theorem bit_hi {x n i : ℕ} (hx : x < 2 ^ n) (hi : n ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

end CFSG
