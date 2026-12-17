module

public import Certificates.Data.Kernel.O8.SA
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.KC.O8.Mat

public theorem colK_eq (M c : Nat) : colK M c = M / 256 ^ c % 256 := by
  change (M >>> (8 * c)) &&& (2 ^ 8 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

end CFSG.KC.O8.Mat
