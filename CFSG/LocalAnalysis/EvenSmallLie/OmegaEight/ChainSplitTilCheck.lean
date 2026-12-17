module

import Certificates.Kernel.OmegaEight.Til
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainSplitTilData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain


theorem tilCheck_spec (ε : Stage1.Eps) : tilCheck ε = true := by
  cases ε
  · exact CertificateChecks.KernelO8.cert3497.1
  · exact CertificateChecks.KernelO8.cert3497.2

end CFSG.EvenSmallLie.OmegaEight.Chain
