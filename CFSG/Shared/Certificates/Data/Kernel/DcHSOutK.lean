module

public import Certificates.Data.Kernel.DcHSOutK
import CFSG.Certificates.Kernel.Spor.Loops

namespace CFSG.KD.HS589207.Tabs
open CFSG.KC.DcHSOutK
set_option maxRecDepth 100000

public theorem eqF_spec {f g : Nat → Nat} (h : eqF f g = true) : ∀ q < 100, f q = g q :=
  fun q hq => Nat.eq_of_beq_eq_true (CFSG.KS.allN_spec h q hq)

end CFSG.KD.HS589207.Tabs
