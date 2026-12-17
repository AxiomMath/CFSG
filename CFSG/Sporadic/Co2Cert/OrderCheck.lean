module

public import CFSG.Monster.B.Mathieu.SylowCore
public import Certificates.Data.CFSGNative.Schreier.Check
public meta import CFSG.Monster.B.Mathieu.SylowCore
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Sporadic.Co2Cert.OrderCheckInputs
import Certificates.Kernel.Sporadic.Co2.Order

public section

namespace CFSG.Sporadic.Co2Cert

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Monster.B.Mathieu

theorem co2Chain_check :
    rawChainOK 2300 co2OrigArrs co2StrongArrs co2BaseArr co2WordArrs 4 = true ∧
    rawOrbitSizes 2300 co2StrongArrs co2BaseArr = [2300, 1408, 567, 192, 30, 4] :=
  CertificateChecks.KernelSpor.Co2Order.facts.1

theorem co2cChain_check :
    rawChainOK 2300 co2cOrigArrs co2cStrongArrs co2cBaseArr co2cWordArrs 4 = true ∧
    rawOrbitSizes 2300 co2cStrongArrs co2cBaseArr = [2300, 1408, 567, 192, 30, 4] :=
  CertificateChecks.KernelSpor.Co2Order.facts.2.1

end CFSG.Sporadic.Co2Cert
