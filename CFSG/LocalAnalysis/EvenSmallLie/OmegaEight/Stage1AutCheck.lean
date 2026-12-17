module

import Certificates.Kernel.OmegaEight.Aut
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.Stage1AutData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Stage1.Model


theorem autCheck_plus : autCheck .plus = true := CertificateChecks.KernelO8.cert3373.1

theorem autCheck_minus : autCheck .minus = true := CertificateChecks.KernelO8.cert3373.2

theorem autChecks (ε : Eps) : autCheck ε = true := by
  cases ε
  · exact autCheck_plus
  · exact autCheck_minus

end CFSG.EvenSmallLie.OmegaEight.Stage1.Model
