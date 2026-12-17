module

public import Certificates.Data.Kernel.Fi22.Cent
import Certificates.Kernel.Fi22Core.Conj

namespace CertificateChecks.KernelFi22Cent
open CFSG.KS
open CFSG.KS.Fi22Cent
open CFSG.KS.Fi22L
open CFSG.Sporadic.Fi22.Native
open CFSG.Sporadic.Th.Native
open CertificateChecks.KernelFi22C
set_option maxRecDepth 400000
set_option exponentiation.threshold 42200

public theorem gA_lt {k : Nat} (hk : k < 3510) : gA k < 3510 := (alpha_get hk).2

end CertificateChecks.KernelFi22Cent
