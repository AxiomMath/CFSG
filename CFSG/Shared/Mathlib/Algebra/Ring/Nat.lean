module

public import Certificates.Data.Kernel.O8.EnumK
import Mathlib.Algebra.Ring.Nat

namespace CFSG.KC.O8
open CFSG.KLie.CT

public theorem testBit_row12' (b l r : ℕ) :
    (row12 b l).testBit r = (decide (r < 12) && b.testBit (12 * l + r)) := by
  unfold row12 fget
  have e : maskN 12 = 2 ^ 12 - 1 := by decide
  change ((b >>> (l * 12)) &&& maskN 12).testBit r = _
  rw [e, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, mul_comm l]
  cases decide (r < 12) <;> simp

end CFSG.KC.O8
