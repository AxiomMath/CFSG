module

import Certificates.Kernel.LocalComp.Weyl3186
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.WeylTData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Weyl

theorem rhoWord_check : rhoWordCheck = true :=
  CertificateChecks.KernelLC.W3186.cert3186.2.1

theorem tGen_check : tGenCheck = true :=
  CertificateChecks.KernelLC.W3186.cert3186.2.2

end CFSG.EvenSmallLie.OmegaEight.Weyl
