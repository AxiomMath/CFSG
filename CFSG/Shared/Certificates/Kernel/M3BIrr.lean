module

public import CFSG.HardMathSupport.MathTwE6.M3BIrrCheck
import Certificates.Kernel.M3BIrr

namespace CertificateChecks.KernelM3BIrr
open CFSG.HardMathSupport.MathTwE6.M3BIrr
open CFSG.KC.M3BIrr

public theorem irrCheck_true : irrCheck () = true := by
  rw [irrCheck_eq, irrBody_congr eqA eqB]
  exact body

end CertificateChecks.KernelM3BIrr
