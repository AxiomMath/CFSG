module

public import Certificates.Data.Kernel.LyOmega.Chart
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KS.LyOm.SB2
open CFSG.KC.LyOm
open CFSG.KC.LL

public theorem bEnt_eq (X i j : ℕ) : bEnt X i j = X / 2 ^ (1332 * i + 12 * j) % 2 ^ 12 := by
  unfold bEnt fldW
  show (X >>> (1332 * i + 12 * j)) &&& ((1 <<< 12) - 1) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

end CFSG.KS.LyOm.SB2
