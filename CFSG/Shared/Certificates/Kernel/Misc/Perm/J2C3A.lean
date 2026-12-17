module

public import Certificates.Kernel.LocalComp.Child3Lemmas
public import Certificates.Kernel.Misc.Perm.J2C3A
import Certificates.Kernel.J2Cover.M22Fold

namespace CertificateChecks.KernelJ2Cover.C16K
open CFSG.KC.Child3
open CertificateChecks.KernelMisc.J2C3 (Z hz)
set_option maxRecDepth 400000

public theorem cZ : CnN 315 9 Z := by quickRfl

end CertificateChecks.KernelJ2Cover.C16K
