module

import Certificates.Kernel.OmegaEight.Orth
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.Stage1Data

public section

namespace CFSG.EvenSmallLie.OmegaEight.Stage1


theorem genCheck_plus : genCheck .plus = true := CertificateChecks.KernelO8.cert3370.1

theorem genCheck_minus : genCheck .minus = true := CertificateChecks.KernelO8.cert3370.2.1

theorem orbitCheck_plus : orbitCheck .plus = true := CertificateChecks.KernelO8.cert3370.2.2.1

theorem orbitCheck_minus : orbitCheck .minus = true :=
  CertificateChecks.KernelO8.cert3370.2.2.2.1

theorem oCheck_plus : oCheck .plus = true := CertificateChecks.KernelO8.cert3370.2.2.2.2.1

theorem oCheck_minus : oCheck .minus = true := CertificateChecks.KernelO8.cert3370.2.2.2.2.2.1

theorem dickCheck_plus : dickCheck .plus = true :=
  CertificateChecks.KernelO8.cert3370.2.2.2.2.2.2.1

theorem dickCheck_minus : dickCheck .minus = true :=
  CertificateChecks.KernelO8.cert3370.2.2.2.2.2.2.2.1

theorem coneCheck_plus : coneCheck .plus = true :=
  CertificateChecks.KernelO8.cert3370.2.2.2.2.2.2.2.2.1

theorem coneCheck_minus : coneCheck .minus = true :=
  CertificateChecks.KernelO8.cert3370.2.2.2.2.2.2.2.2.2

theorem checks (ε : Eps) : genCheck ε = true ∧ orbitCheck ε = true ∧ oCheck ε = true ∧
    dickCheck ε = true ∧ coneCheck ε = true := by
  cases ε
  · exact ⟨genCheck_plus, orbitCheck_plus, oCheck_plus, dickCheck_plus, coneCheck_plus⟩
  · exact ⟨genCheck_minus, orbitCheck_minus, oCheck_minus, dickCheck_minus, coneCheck_minus⟩

end CFSG.EvenSmallLie.OmegaEight.Stage1
