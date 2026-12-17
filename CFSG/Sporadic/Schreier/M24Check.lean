
module


public import CFSG.Sporadic.Schreier.M24Data
public meta import CFSG.Sporadic.Schreier.M24Data
import Certificates.Kernel.SporSch.Mathieu.M24Facts

public section

namespace CFSG.Sporadic.Schreier

open CFSG.Certificates CFSG.Sporadic.Mathieu CFSG.Sporadic.Schreier.Native

theorem m24Certificate_check : m24Certificate.check = true :=
  CertificateChecks.KernelSporSch.M24OC.facts2198.1

end CFSG.Sporadic.Schreier
