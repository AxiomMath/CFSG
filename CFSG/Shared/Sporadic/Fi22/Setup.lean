module

public import CFSG.Sporadic.Fi22.Setup
public import Certificates.Data.Kernel.Fi22.Orb
import Certificates.Kernel.Fi22Core.OrbData

namespace CertificateChecks.KernelFi22S
open CFSG.Sporadic.Fi22
open CFSG.Sporadic.Fi22.Native
open CertificateChecks.KernelFi22C
set_option maxRecDepth 400000

public theorem orb_eq : orb = orbL := by
  unfold orb
  exact orbitData_eq

end CertificateChecks.KernelFi22S
