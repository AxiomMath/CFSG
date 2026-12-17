
module


public import CFSG.Sporadic.Schreier.M23Data
public meta import CFSG.Sporadic.Schreier.M23Data
import Certificates.Kernel.SporSch.Mathieu.M23Facts
public import CFSG.Sporadic.Schreier.ClassSum

public section

namespace CFSG.Sporadic.Schreier

open CFSG.Certificates CFSG.Sporadic.Schreier.Native

theorem m23Certificate_check : m23Certificate.check = true :=
  CertificateChecks.KernelSporSch.M23OC.facts2196.1

end CFSG.Sporadic.Schreier
