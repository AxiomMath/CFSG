module

public import CFSG.Monster.GMS.S365Facts
public import CFSG.Monster.GMS.Leech.Linear
public import CFSG.Sporadic.Co1.Module.Pairs
public import CFSG.Monster.Tri.ASegFactsCo1WInputs
public import Certificates.Kernel.Co1M.Orb98280
import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.Sporadic.Co1.Module.OddFacts
import Certificates.Kernel.Co1M.C10076

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelCo1M

open CFSG.KC.Co1M CFSG.KC.VecK CFSG.Sporadic.SmallF2.Native CFSG.Sporadic.Co1.Module
  CFSG.Sporadic.Co1.Module.Pairs CFSG.Monster.Tri

theorem wCheck_true : wCheck = true := by
  unfold wCheck
  simp only [tyLab76]
  quickRfl

theorem baseCheck_true : baseCheck = true := by
  unfold baseCheck
  simp only [tyLab76]
  quickRfl

end CertificateChecks.KernelCo1M

end
