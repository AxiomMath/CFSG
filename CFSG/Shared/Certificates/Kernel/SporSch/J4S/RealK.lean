module

public import CFSG.Certificates.Kernel.SporSch.J4SPairSound
public import Certificates.Kernel.J4Q.MatData
import Certificates.Kernel.SporSch.J4S.RealK

namespace CertificateChecks.KernelJ4Gam
open CFSG.KD.J4Q
open CFSG.KS.SporSch.J4B
open CFSG.Sporadic.J4Schreier
set_option maxRecDepth 400000

public theorem pBn : PairOK Bn B Bi :=
  ⟨CertificateChecks.KernelSporSch.J4Real.hB, CertificateChecks.KernelSporSch.J4Real.hB3⟩

end CertificateChecks.KernelJ4Gam

namespace CertificateChecks.KernelJ4Gam
open CFSG.KD.J4Q
open CFSG.KS.SporSch.J4B
open CFSG.Sporadic.J4Schreier
set_option maxRecDepth 400000

public theorem pAn : PairOK An A A :=
  ⟨CertificateChecks.KernelSporSch.J4Real.hA, CertificateChecks.KernelSporSch.J4Real.hA⟩

end CertificateChecks.KernelJ4Gam
