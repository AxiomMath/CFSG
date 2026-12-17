module

public import Certificates.Data.Kernel.BfsPin
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.PermTool
open CFSG.KC.BfsPin

public theorem packA_cons_eq {w x : Nat} (M : List Nat) (hx : x < 2 ^ w) :
    packA w (x :: M) = packA w M * 2 ^ w + x := by
  change x ||| (packA w M <<< w) = _
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]

end CFSG.KC.PermTool
