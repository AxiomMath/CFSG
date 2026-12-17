module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalSp44J2
import Certificates.Kernel.LocalComp.J2Std.A4
import Certificates.Kernel.LocalComp.J2Std.Std

public section

namespace CFSG.ComponentClassification.RankTwoClassical.J2Std

theorem j2A4Facts :
    J2A4Facts :=
  j2A4Facts_of_check CertificateChecks.KernelLC.J2Std.j2StdCheck_eq_true CertificateChecks.KernelLC.J2Std.j2A4Check_eq_true

end CFSG.ComponentClassification.RankTwoClassical.J2Std
