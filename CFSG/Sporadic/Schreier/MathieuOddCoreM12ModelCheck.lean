module

public import CFSG.Sporadic.Schreier.MathieuOddCoreM12ModelData
public meta import CFSG.Sporadic.Schreier.MathieuOddCoreM12ModelData
import Certificates.Kernel.SporSch.Mathieu.M12MFacts
public import CFSG.Sporadic.Schreier.MathieuOddCoreM12
public meta import CFSG.Sporadic.Schreier.MathieuOddCoreM12
public import CFSG.Sporadic.Schreier.MathieuOddCoreModel
public meta import CFSG.Sporadic.Schreier.MathieuOddCoreModel
public import CFSG.Sporadic.Schreier.MathieuOddCoreOuter
public meta import CFSG.Sporadic.Schreier.MathieuOddCoreOuter

public section

namespace CFSG.Sporadic.Schreier

open CFSG.Certificates CFSG.Sporadic.Mathieu CFSG.Sporadic.Schreier.Native

theorem m12D_check : m12D.check = true ∧ m12D.orderCertificate = 95040 :=
  CertificateChecks.KernelSporSch.M12MOC.facts.1

theorem m12_sigma_cover :
    repsOK 24 (pairTables m12A1 m12B1) (pairTables m12A1⁻¹ m12B1⁻¹)
      (cosetOrderTables m12D m12Sigma 2) ([m12Sigma].map toTable) 1000 = true ∧
    repSizes 24 (pairTables m12A1 m12B1) (pairTables m12A1⁻¹ m12B1⁻¹)
      ([m12Sigma].map toTable) 1000 = [792] ∧
    ordTest 24 2 (toTable m12Sigma) = true :=
  CertificateChecks.KernelSporSch.M12MOC.facts.2.2.1

theorem m12_sigma_cent :
    m12SigmaCentQ.check = true ∧ m12SigmaCentQ.orderCertificate = 120 ∧
    (m12SigmaCentWords.map (evalCodes [m12A1, m12B1])).all
      (fun h => commT 24 (toTable h) (toTable m12Sigma)) = true ∧
    oddWitnessOK 24 15 (allTables m12SigmaCentQ) = true :=
  CertificateChecks.KernelSporSch.M12MOC.facts.2.2.2

end CFSG.Sporadic.Schreier

end

namespace CFSG.ComponentClassification.M12Cover
open CFSG.Sporadic.Schreier

public theorem sigma_inv : m12Sigma⁻¹ = m12Sigma := inv_eq_of_mul_eq_one_left CertificateChecks.KernelSporSch.M12MOC.ssq

end CFSG.ComponentClassification.M12Cover
