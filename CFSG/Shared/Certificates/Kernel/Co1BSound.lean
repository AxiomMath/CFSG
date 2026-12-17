module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Certificates.Data.CFSGNative.Co1Schreier.Base
public import Certificates.Data.Kernel.Co1B
import CFSG.Certificates.Kernel.Co1BSound
import CFSG.Certificates.Kernel.SporSch.Co1BfsSound

namespace CertificateChecks.KernelCo1Syl5
open CFSG.KS.SporSch.M24
open CFSG.KS.Raw
open CFSG.Sporadic.Co1Schreier.Native
open CFSG.KC.Co1B (powWK mulWK oneK)
set_option maxRecDepth 400000

public theorem one_u : one = unpack 24 24 oneK :=
  CFSG.KC.Co1B.one_eq.trans (unpackR_eq_unpack _)

end CertificateChecks.KernelCo1Syl5

namespace CertificateChecks.KernelCo1B.C25171
open CFSG.KS.SporSch.M24
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem eqU (A B : Nat) : (unpack 24 24 A == unpack 24 24 B) = CFSG.KC.Co1B.eqK A B := by
  rw [← unpackR_eq_unpack, ← unpackR_eq_unpack]
  exact CFSG.KC.Co1B.beq_unpack A B

end CertificateChecks.KernelCo1B.C25171
