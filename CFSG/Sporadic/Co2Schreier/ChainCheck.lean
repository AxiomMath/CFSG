
module


public import CFSG.Sporadic.Co2Schreier.Arrays
public import Certificates.Data.CFSGNative.Schreier.Check
public meta import CFSG.Sporadic.Co2Schreier.Arrays
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Sporadic.Co2Schreier.ChainCheckInputs
import Certificates.Kernel.SporSch.Co2M.Chains2049
public import Certificates.Kernel.SporSch.Co2M.Chains2049Base

public section

namespace CFSG.Sporadic.Co2Schreier

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Monster.B.Mathieu

theorem chainS_check : recordOK 2300 localRec.chains.S 4 = true ∧
    recordOrbits 2300 localRec.chains.S = [256, 256, 4] :=
  CertificateChecks.KernelSporSch.Co2M.facts2049.2.2.1

end CFSG.Sporadic.Co2Schreier
