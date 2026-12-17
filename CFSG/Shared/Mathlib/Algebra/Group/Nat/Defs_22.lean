module

public import Certificates.Data.Kernel.Misc.CentSrch
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Certificates.Kernel.Spor.RawOrbEval

namespace CFSG.KC.CentSrch
open CFSG.KS
open CFSG.KS.Raw

public theorem cs_wAt (Wd l : ℕ) : wAt Wd l = Wd / 2 ^ (16 * l) % 2 ^ 16 :=
  Orb.fld_eq Wd (16 * l) 16

end CFSG.KC.CentSrch
