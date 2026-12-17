module

public import CFSG.Certificates.Kernel.Common.Lce
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.Certificates.Co1D
open CFSG.KC
open scoped Pointwise

public theorem wLet_eq (W i : ℕ) : wLet W i = W / 256 ^ i % 256 := by
  change W >>> (8 * i) &&& 255 = _
  have h : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, two_pow_eight_mul]

end CFSG.Certificates.Co1D
