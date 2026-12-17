module

public import Certificates.Data.Kernel.Spor.Chain
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.Fi22D4
open CFSG.KC.Enum
open CFSG.KS

public theorem _root_.CFSG.KS.PEnumR.pg_div (w P i : Nat) : pg w (mask w) P i = P / 2 ^ (w * i) % 2 ^ w := by
  change Nat.land (Nat.shiftRight P (w * i)) (Nat.sub (1 <<< w) 1) = _
  rw [Nat.shiftLeft_eq, one_mul]
  change (P >>> (w * i)) &&& (2 ^ w - 1) = _
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

end CFSG.KC.Fi22D4

namespace CFSG.KC.L34Syl.SB

public theorem mask_eq (w : Nat) : CFSG.KS.mask w = 2 ^ w - 1 := by
  change (1 <<< w) - 1 = _
  rw [Nat.one_shiftLeft]

end CFSG.KC.L34Syl.SB
