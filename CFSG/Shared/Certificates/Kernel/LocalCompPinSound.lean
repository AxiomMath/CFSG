module

public import Certificates.Kernel.LocalComp.SHatClosed.Enum
import CFSG.Certificates.Kernel.BfsPinSetSound
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.LocalCompPinSound

namespace CertificateChecks.KernelLC.SHatD
open CFSG.KS.Raw
open CFSG.KC.BfsPin
open CFSG.ComponentClassification.AS81.Census
set_option maxRecDepth 400000

public theorem gens_eq : (#[f2perm g1M, f2perm g2M] : Array (Array Nat)).size = SHatL.ng ∧
    ∀ k < SHatL.ng, (#[f2perm g1M, f2perm g2M] : Array (Array Nat))[k]! = unpack 64 7 (SHatL.G k) :=
  binds_of_listK rfl (by quickRfl)

end CertificateChecks.KernelLC.SHatD
