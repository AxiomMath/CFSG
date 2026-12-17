module

import Certificates.Kernel.OmegaEight.Orth
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainInvData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain

open Stage1


theorem invCheck_plus : invCheck .plus = true := CertificateChecks.KernelO8.cert3491.1

theorem invCheck_minus : invCheck .minus = true := CertificateChecks.KernelO8.cert3491.2

theorem invCheck_spec (ε : Eps) : invCheck ε = true := by
  cases ε
  · exact invCheck_plus
  · exact invCheck_minus

end CFSG.EvenSmallLie.OmegaEight.Chain
