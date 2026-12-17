module

public import CFSG.Certificates.Kernel.Co1F2Sound
import CFSG.Certificates.Kernel.Co1M.GmsPathSound

namespace CertificateChecks.KernelCo1M
open CFSG.KC.GmsPath
open CFSG.KC.M1F2
open CFSG.Sporadic.SmallF2.Native
set_option maxRecDepth 400000

public theorem vec_unpack (M v : Nat) : vecMulN 24 (CFSG.KC.Co1F2.unpackR 24 M) v = vmF 24 M v :=
  vecMulN_eq_vmF (fun j hj => CFSG.KC.GmsPath.unpackR_rowF M j hj) v

end CertificateChecks.KernelCo1M
