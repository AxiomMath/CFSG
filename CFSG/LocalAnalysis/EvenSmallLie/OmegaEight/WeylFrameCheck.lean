module

import Certificates.Kernel.LocalComp.Weyl3188
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.WeylFrameData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Weyl

theorem equiv_check : equivCheck = true :=
  CertificateChecks.KernelLC.W3188.cert3188.1

theorem frame_check : frameCheck = true :=
  CertificateChecks.KernelLC.W3188.cert3188.2.1

theorem singer_check : singerCheck = true :=
  CertificateChecks.KernelLC.W3188.cert3188.2.2

end CFSG.EvenSmallLie.OmegaEight.Weyl
