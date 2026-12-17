module

import Certificates.Kernel.SporSch.Co2M.P0Facts
public import CFSG.Sporadic.Co2Schreier.ThreeCheckInputs
public meta import CFSG.Sporadic.Co2Schreier.ThreeCheckInputs

public section

namespace CFSG.Sporadic.Co2Schreier

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Monster.B.Mathieu

theorem p0Enum_check : enumOK p0Arrs 81 enumP0 = true :=
  CertificateChecks.KernelSporSch.Co2M.facts719101.1

end CFSG.Sporadic.Co2Schreier
