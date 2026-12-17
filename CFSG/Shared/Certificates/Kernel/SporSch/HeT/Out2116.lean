module

public import CFSG.Certificates.Kernel.SporSch.PairJ3CntSound
import Certificates.Kernel.SporSch.HeT.Out2116

namespace CertificateChecks.KernelHeLoc.Five
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.SporSch
open CFSG.Monster.B.Co2
open CertificateChecks.KernelSporSch
set_option maxRecDepth 400000

public theorem repF_of_rep {p : Nat} {u : Equiv.Perm (Fin 8330)} (h : Rep 8330 (unpack 8330 14 p) u) :
    RepF 8330 (pg 14 (mask 14) p) u := fun x hx => by
  rw [← HeO16.unpackGet hx]
  exact h ⟨x, hx⟩

end CertificateChecks.KernelHeLoc.Five
