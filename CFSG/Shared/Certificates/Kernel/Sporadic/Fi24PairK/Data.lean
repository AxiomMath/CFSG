module

public import Certificates.Kernel.Sporadic.Fi24PairK.Data

namespace CFSG.KD.Fi24PairK
open CFSG.KC
variable (hn : ∀ g < 27, nck g = true)

omit hn in
public theorem NV_lt13 {j : Nat} (h : j < 13) : NV j = CFSG.KD.Fi24Net.NW j := by
  funext l
  unfold NV
  rw [Nat.blt_eq.mpr h]

end CFSG.KD.Fi24PairK
