module

public import CFSG.Certificates.Kernel.Misc.T46Defs
public import Certificates.Data.Kernel.Misc.T46
import CFSG.Certificates.Kernel.Spor.PK.F4Code

namespace CFSG.KC.Misc.Xi
open CFSG.F4.Native
open CFSG.KC.Misc.T46
open CFSG.KS.PK
open CFSG.KC.Misc
set_option exponentiation.threshold 10000

public theorem tvGensG_eq (UL : List Nat) : tvGensG UL.toArray = (gensK UL).toArray := by
  unfold tvGensG
  rw [List.filter_toArray, List.push_toArray, gensK_eq]

end CFSG.KC.Misc.Xi
