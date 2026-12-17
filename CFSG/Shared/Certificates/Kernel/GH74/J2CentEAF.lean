module

public import Certificates.Data.J2CentEACheck
import Certificates.Kernel.GH74.J2CentEAF

namespace CertificateChecks.KernelGH74.J2CentEA
open CertificateChecks.KernelGH74
open CFSG.Sporadic.J2
set_option maxRecDepth 400000

public theorem check_ok : j2CentEACheck = true := by
  unfold j2CentEACheck
  rw [commSq_ok, rankK_ok', sqB_ok']
  rfl

end CertificateChecks.KernelGH74.J2CentEA
