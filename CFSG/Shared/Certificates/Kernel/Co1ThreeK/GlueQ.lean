module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1ThreeDefs
import Certificates.Kernel.Co1ThreeK.GlueQ

namespace CertificateChecks.KernelCo1ThreeK
open CFSG.Sporadic.Co1Schreier
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1T (lG wG eltG aGA SplitData qG Qg root mem_expVecs_iff)
set_option maxRecDepth 400000

public theorem card_QgK : Nat.card Qg = 3 ^ 9 := by
  rw [Qg_eq]
  exact card_closure qHypK eQ_injK

end CertificateChecks.KernelCo1ThreeK
