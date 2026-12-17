module

public import CFSG.Certificates.Kernel.McL.Perm
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.Certificates.McLLab
open CFSG.KC

public theorem pget_eq (p i : ℕ) : McL.pget p i = p / 64 ^ i % 64 := by
  change (p >>> (6 * i)) &&& (2 ^ 6 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

end CFSG.Certificates.McLLab
