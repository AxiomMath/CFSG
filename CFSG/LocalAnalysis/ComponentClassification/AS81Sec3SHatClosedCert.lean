module

import Certificates.Kernel.LocalComp.SHatClosed.Check
public import Certificates.Data.AS81SHatClosed

public section

namespace CFSG.ComponentClassification.AS81.SHatClosed


theorem f1_check : f1OK = true := CertificateChecks.KernelLC.SHatD.shat_checks.1

theorem f2_check : f2OK = true := CertificateChecks.KernelLC.SHatD.shat_checks.2.1

theorem f3_check : f3OK = true := CertificateChecks.KernelLC.SHatD.shat_checks.2.2

end CFSG.ComponentClassification.AS81.SHatClosed
