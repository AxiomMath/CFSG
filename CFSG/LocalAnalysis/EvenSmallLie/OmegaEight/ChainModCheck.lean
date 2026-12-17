module

import Certificates.Kernel.OmegaEight.CohCert
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainModSpans

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain

open Stage1


theorem endCheck_spec (ε : Eps) : endSpans ε := by
  cases ε
  · exact CertificateChecks.KernelO8.CohCert.endSpans_plus
  · exact CertificateChecks.KernelO8.CohCert.endSpans_minus

theorem modCheck_spec (ε : Eps) : modSpans ε := by
  cases ε
  · exact CertificateChecks.KernelO8.CohCert.modSpans_plus
  · exact CertificateChecks.KernelO8.CohCert.modSpans_minus

end CFSG.EvenSmallLie.OmegaEight.Chain
