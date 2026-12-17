module

public import CFSG.Certificates.Kernel.Local.LargeCore.Grp
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KS.SporSch.HNXP
open CFSG.KC.LL

public theorem fldW_eq (r o w : Nat) : fldW r o w = r / 2 ^ o % 2 ^ w := by
  unfold fldW
  change (r >>> o) &&& ((1 <<< w) - 1) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

end CFSG.KS.SporSch.HNXP
