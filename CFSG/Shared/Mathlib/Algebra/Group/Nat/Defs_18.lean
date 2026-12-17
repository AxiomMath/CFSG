module

public import Certificates.Data.Kernel.Misc.Oq
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.Misc.Oq

public theorem fld6_eq (P i : ℕ) : fld6 P i = P / 64 ^ i % 64 := by
  have h : fld6 P i = (P >>> (6 * i)) &&& (2 ^ 6 - 1) := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq

public theorem fld9_eq (P i : ℕ) : fld9 P i = P / 512 ^ i % 512 := by
  have h : fld9 P i = (P >>> (9 * i)) &&& (2 ^ 9 - 1) := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

end CFSG.KC.Misc.Oq
