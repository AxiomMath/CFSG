module

public import Certificates.Data.Kernel.Co1F2
import Mathlib.Data.List.GetD

namespace CFSG.KC.Co1M
open CFSG.KC.Co1F2

public theorem getL_lt {L : List Nat} {k : Nat} (hk : k < L.length) : getL 0 L k = L[k] := by
  rw [Sporadic.Co1.Module.Odd.getL73, List.getD_eq_getElem _ _ hk]

end CFSG.KC.Co1M
