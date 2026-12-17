module

public import CFSG.Certificates.Kernel.Co1F2Sound
public import Certificates.Data.CFSGNative.Co1Schreier.Base
public import Certificates.Data.Kernel.Co1BW
import CFSG.Certificates.Kernel.Co1BMulSound

namespace CertificateChecks.KernelCo1B
open CFSG.KC.Co1F2
open CFSG.KC.Co1B
open CFSG.Sporadic.Co1Schreier.Native
set_option maxRecDepth 100000

public theorem mul_unpackWK (A B : Nat) : mul (unpackR 24 A) (unpackR 24 B) = unpackR 24 (mulWK A B) :=
  CFSG.KC.F2W.mul_unpackW A B

end CertificateChecks.KernelCo1B
