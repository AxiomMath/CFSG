module

public import Certificates.Data.Kernel.OpsF2K
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Certificates.Kernel.F2WordSound

namespace CFSG.KC.OpsF2K
open CFSG.KC.M1F2

public theorem appK_ltF (d X n v : Nat) (hv : v < 2 ^ d) : appK d X n v < 2 ^ d := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih => exact ih (v := vmF d X v) (CFSG.KC.F2W.vmF_lt d X v)

end CFSG.KC.OpsF2K
