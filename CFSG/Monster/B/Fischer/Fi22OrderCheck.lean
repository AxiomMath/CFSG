module

public import CFSG.Monster.B.Fischer.PinnedChain
public import Certificates.Data.CFSGNative.Schreier.Check
public meta import CFSG.Monster.B.Fischer.PinnedChain
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Monster.B.Fischer.Fi22OrderCheckInputs
import Certificates.Kernel.Sporadic.Fi22.C3147

public section

namespace CFSG.Monster.B.Fischer

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

theorem fi22Order_check :
    rawChainOK 3510 fi22OrigArrs fi22StrongArrs fi22BaseArr fi22WordArrs 4 = true ∧
    rawOrbitSizes 3510 fi22StrongArrs fi22BaseArr = [3510, 2816, 567, 720, 8, 2] :=
  CertificateChecks.KernelSpor.Fi22C3147.facts3147.1

end CFSG.Monster.B.Fischer
