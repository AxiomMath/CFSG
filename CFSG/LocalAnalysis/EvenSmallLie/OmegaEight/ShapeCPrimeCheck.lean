module

import Certificates.Kernel.OmegaEight.CPrimeEval
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ShapeCPrimeData

public section

namespace CFSG.EvenSmallLie.OmegaEight.CPrime

open CFSG.EvenSmallLie.OmegaEight.Stage1


theorem cprimeChecks (ε : Eps) : reflRowsCheck ε = true ∧ reflQfCheck ε = true ∧
    sigmaCheck ε = true ∧ transNCheck ε = true ∧ sumCheck ε = true := by
  cases ε
  · exact ⟨CertificateChecks.KernelO8.cp_reflRows_plus, CertificateChecks.KernelO8.cp_reflQf_plus, CertificateChecks.KernelO8.cp_sigma_plus, CertificateChecks.KernelO8.cp_transN_plus,
      CertificateChecks.KernelO8.cp_sum_plus⟩
  · exact ⟨CertificateChecks.KernelO8.cp_reflRows_minus, CertificateChecks.KernelO8.cp_reflQf_minus, CertificateChecks.KernelO8.cp_sigma_minus, CertificateChecks.KernelO8.cp_transN_minus,
      CertificateChecks.KernelO8.cp_sum_minus⟩

end CFSG.EvenSmallLie.OmegaEight.CPrime
