module

public import CFSG.Sporadic.Co1.Module.OddProg
public import Certificates.Kernel.Co1M.Data10071R
import CFSG.Certificates.Kernel.Common.Harness
import Certificates.Kernel.Co1Cover.Bridge

namespace CertificateChecks.KernelCo1M
open CFSG.KD.Co1M
open CFSG.Sporadic.Co1.Module
open CFSG.Sporadic.Co1.Module.Odd
set_option maxRecDepth 400000

public theorem c71_progL : PROG71 = prog := eq_of_beq (by quickRfl)

end CertificateChecks.KernelCo1M
