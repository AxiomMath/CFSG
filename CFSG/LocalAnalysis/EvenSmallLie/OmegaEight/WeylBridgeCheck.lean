module

import Certificates.Kernel.LocalComp.Weyl3185
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.WeylBridgeData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Weyl

theorem pair_check : pairCheck = true :=
  CertificateChecks.KernelLC.W3185.cert3185.1

theorem zWord_check : zWordCheck = true :=
  CertificateChecks.KernelLC.W3185.cert3185.2.1

theorem om_check : omCheck = true :=
  CertificateChecks.KernelLC.W3185.cert3185.2.2.1

theorem sZero_check : sZeroCheck = true :=
  CertificateChecks.KernelLC.W3185.cert3185.2.2.2.1

theorem triality_check : trialityCheck = true :=
  CertificateChecks.KernelLC.W3185.cert3185.2.2.2.2

end CFSG.EvenSmallLie.OmegaEight.Weyl
