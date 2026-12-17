module

import Certificates.Kernel.OmegaEight.Til
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainSplitZData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain


theorem zCheck_spec (ε : Stage1.Eps) : zCheck ε = true := by
  cases ε
  · exact CertificateChecks.KernelO8.cert3498.1
  · exact CertificateChecks.KernelO8.cert3498.2

end CFSG.EvenSmallLie.OmegaEight.Chain
