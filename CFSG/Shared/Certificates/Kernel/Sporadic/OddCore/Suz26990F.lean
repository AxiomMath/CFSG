module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.SuzPinCheck
import Certificates.Kernel.Sporadic.OddCore.Suz26990F

namespace CertificateChecks.KernelSpor.S26990
open CFSG.EvenSporadicStandard.Induction
set_option maxRecDepth 400000

public theorem check26990 : suzPinCheck = true := by
  unfold suzPinCheck
  rw [lettersC, e8, perf, commC, kc]
  rfl

end CertificateChecks.KernelSpor.S26990
