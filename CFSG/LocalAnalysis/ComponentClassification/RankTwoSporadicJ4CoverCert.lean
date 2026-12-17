module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicJ4Cover
import Certificates.Kernel.CosetJ.J4

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.J4

theorem j4NoDoubleCover_checked :
    J4NoDoubleCover :=
  j4NoDoubleCover CertificateChecks.KernelCosetJ.J4.foxCert CertificateChecks.KernelCosetJ.J4.formCert

end CFSG.ComponentClassification.RankTwoSporadic.J4
