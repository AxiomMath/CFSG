module

import Certificates.Kernel.OmegaEight.Cone
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainSplitConeData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain


theorem splitConeCheck_spec (ε : Stage1.Eps) : splitConeCheck ε = true := by
  cases ε
  · exact CertificateChecks.KernelO8.cert3496.1
  · exact CertificateChecks.KernelO8.cert3496.2

end CFSG.EvenSmallLie.OmegaEight.Chain
