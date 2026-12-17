module

import Certificates.Kernel.OmegaEight.Chain4Eval
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainZ4Data

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain

open Stage1


theorem relCheck4_spec (ε : Eps) : relCheck4 ε = true := by
  cases ε
  · exact CertificateChecks.KernelO8.z4_relCheck4_plus
  · exact CertificateChecks.KernelO8.z4_relCheck4_minus

theorem centerCheck_spec (ε : Eps) : centerCheck ε = true := by
  cases ε
  · exact CertificateChecks.KernelO8.z4_centerCheck_plus
  · exact CertificateChecks.KernelO8.z4_centerCheck_minus

end CFSG.EvenSmallLie.OmegaEight.Chain
