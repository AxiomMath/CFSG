module

public import CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOneOqData
public import Certificates.Data.Kernel.Misc.Oq

namespace CFSG.KC.Misc.Oq
open CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
open CFSG.KC.Misc

public theorem wp_eq (v : ℕ) : wp v = wpart v := by
  unfold wp wpart
  rw [Nat.or_assoc]
  rfl

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq
open CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
open CFSG.KC.Misc

public theorem xp_eq (v : ℕ) : xp v = xpart v := by
  unfold xp xpart
  rw [Nat.or_assoc]
  rfl

end CFSG.KC.Misc.Oq
