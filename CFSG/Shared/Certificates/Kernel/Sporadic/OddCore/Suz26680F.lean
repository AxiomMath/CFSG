module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.LocBSSuzCheck
import Certificates.Kernel.Sporadic.OddCore.Suz26680F

namespace CertificateChecks.KernelSpor.S26680
open CFSG.EvenSporadicStandard.Solomon78
set_option maxRecDepth 400000

public theorem check26680 : suzRowCheck = true := by
  unfold suzRowCheck
  rw [lettersC, invC, relC, fixC, genC, clsC, zC]
  rfl

end CertificateChecks.KernelSpor.S26680
