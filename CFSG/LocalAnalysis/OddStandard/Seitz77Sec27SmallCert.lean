module

public import CFSG.LocalAnalysis.OddStandard.Seitz77Sec27Small
import Certificates.Kernel.Seitz77.J2U0K
import Certificates.Kernel.Sporadic.PSp45.Census
public meta import Certificates.Data.Seitz77Sec27SmallJ2
public meta import Certificates.Data.Seitz77Sec27SmallU42

public section

namespace CFSG.OddStandard.Seitz77

theorem notU42_of_certificate :
    NotU42 :=
  notU42 CertificateChecks.KernelSpor.PSp45.c6129census

theorem notJ2_of_certificate :
    NotJ2 :=
  notJ2 CertificateChecks.KernelSeitz77.J2U0K.j2U0Check_true

end CFSG.OddStandard.Seitz77
