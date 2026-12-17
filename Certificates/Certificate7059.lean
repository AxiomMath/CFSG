module

public import Certificates.Kernel.Sporadic.Fi24Oct.Group
import Certificates.Kernel.Sporadic.Fi24OrbL.Cls

public section

namespace Certificates

open CertificateChecks

theorem certificate7059 : 
    CFSG.Sporadic.Fi24.OctadFacts :=
  CFSG.KD.Fi24Oct.Group.octadFacts_of KernelFi24OrbL.bridge

end Certificates
