module

public import Certificates.Data.Kernel.Misc.O62
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero

namespace CFSG.KC.Misc.O62

public theorem bitK_eq (v k : ℕ) : bitK v k = if v.testBit k then 1 else 0 := by
  unfold bitK
  show (v >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]

end CFSG.KC.Misc.O62
