module

public import Certificates.Data.Kernel.Spor.Prim
import CFSG.Certificates.Kernel.Common.Harness

namespace CertificateChecks.KernelLC.M12End
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Prim
set_option maxRecDepth 400000

public theorem kPid : canonK 24 5 (mask 5) (24 * 5) (pidn 24 5) = true := by quickRfl

end CertificateChecks.KernelLC.M12End
