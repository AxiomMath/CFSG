module

public import Certificates.Data.Kernel.J2Enum
import CFSG.Certificates.Kernel.Spor.PcompFacts

namespace CFSG.KC.J2Odd.Pf
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KC.J2Enum

public theorem itP_succ (f : Nat → Nat) (k p : Nat) : itP f (k + 1) p = f (itP f k p) :=
  PF.strictN_eqP _ _

end CFSG.KC.J2Odd.Pf
