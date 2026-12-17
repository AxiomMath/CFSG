module

public import Certificates.Kernel.Sporadic.Fi22.F1OuterT
import CFSG.Certificates.Kernel.Spor.TextSound

namespace CertificateChecks.KernelSpor.Fi22C3151
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Text
open CFSG.Monster.B.Fischer
open CertificateChecks.KernelSpor
set_option maxRecDepth 400000

public theorem arr_eq {L : Nat} (hL : L < 151) : fi22OuterArr3510 L = unpack 3510 12 (Fi22OutT.L L) := by
  have h := hexBind_sound Fi22OutT.all L hL
  rw [Nat.zero_add, ← Fi22OutT.eq] at h
  exact h

end CertificateChecks.KernelSpor.Fi22C3151
