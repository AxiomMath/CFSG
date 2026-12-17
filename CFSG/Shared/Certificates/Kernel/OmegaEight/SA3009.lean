module

public import Certificates.Kernel.OmegaEight.SA3009K
import Certificates.Kernel.OmegaEight.SA3009

namespace CertificateChecks.KernelO8
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

public theorem rep_pc {p q : ℕ} {g h : Equiv.Perm (Fin 360)} (hp : cn p = true)
    (hq : cn q = true) (rp : Rep 360 (unpack 360 9 p) g) (rq : Rep 360 (unpack 360 9 q) h) :
    Rep 360 (unpack 360 9 (pc p q)) (g * h) := by
  rw [← compA_pc hp hq]
  exact rep_compA rp rq

end CertificateChecks.KernelO8
