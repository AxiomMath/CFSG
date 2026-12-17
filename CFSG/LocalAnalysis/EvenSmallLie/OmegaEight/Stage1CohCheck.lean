module

import Certificates.Kernel.OmegaEight.CohCert
import Certificates.Kernel.OmegaEight.CohChecks
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.Stage1CohSpans

public section

namespace CFSG.EvenSmallLie.OmegaEight.Stage1


theorem cohChecks (ε : Eps) : relCheck6 ε = true ∧ gamSpans ε ∧ extSpans ε := by
  cases ε
  · exact ⟨CertificateChecks.KernelO8.CohCert.relP, CertificateChecks.KernelO8.CohCert.gamSpans_plus, CertificateChecks.KernelO8.CohCert.extSpans_plus⟩
  · exact ⟨CertificateChecks.KernelO8.CohCert.relM, CertificateChecks.KernelO8.CohCert.gamSpans_minus, CertificateChecks.KernelO8.CohCert.extSpans_minus⟩

end CFSG.EvenSmallLie.OmegaEight.Stage1
