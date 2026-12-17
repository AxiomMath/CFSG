module

public import CFSG.Sporadic.Co2Jc.Native.Simple
import Certificates.Kernel.Co2Jc.Simple

namespace CertificateChecks.KernelCo2Jc
open CFSG.Sporadic.Co2Jc.Native
set_option maxHeartbeats 0
set_option maxRecDepth 400000

public theorem simple_check : simpleOK () = true := by
  rw [simpleOK, simple_g, simple_perf, simple_u, simple_h, simple_fix, simple_nc]
  rfl

end CertificateChecks.KernelCo2Jc
