module

public import Certificates.Data.TabSuzFuse
public import Certificates.Kernel.SuzPump.Pair
import CFSG.Certificates.Kernel.Common.Harness
import Certificates.Data.Kernel.HeDihK

namespace CertificateChecks.KernelSuzB17322
open CertificateChecks.KernelSuzPump
open CFSG.HardMathSupport.Dickson.I271.TabSuzFuse
set_option maxRecDepth 400000

public theorem rbX : (reb xBTuple).2.2 = true := by quickRfl

end CertificateChecks.KernelSuzB17322
