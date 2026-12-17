module

import Certificates.Kernel.LocalComp.Weyl3220
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.WeylCentData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Weyl

theorem dFix_check : dFixCheck = true :=
  CertificateChecks.KernelLC.W3220.cert3220.1

theorem sOrbit_check : sOrbitCheck = true :=
  CertificateChecks.KernelLC.W3220.cert3220.2.1

theorem frameRefl_check : frameReflCheck = true :=
  CertificateChecks.KernelLC.W3220.cert3220.2.2.1

theorem wt2Fix_check : wt2FixCheck = true :=
  CertificateChecks.KernelLC.W3220.cert3220.2.2.2.1

theorem triple_check : tripleCheck = true :=
  CertificateChecks.KernelLC.W3220.cert3220.2.2.2.2.1

theorem pair2_check : pairCheck2 = true :=
  CertificateChecks.KernelLC.W3220.cert3220.2.2.2.2.2

end CFSG.EvenSmallLie.OmegaEight.Weyl
