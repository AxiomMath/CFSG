module

public import Certificates.Kernel.NT44.Pack
import CFSG.Certificates.Kernel.Misc.PermClosSound
import Certificates.Kernel.NT44.Inv

namespace CertificateChecks.KernelNT44.CommGlue
open CFSG.KC.Enum (pg pcomp permOK pidn)
open CFSG.KS (mask)
open CFSG.KC.Misc.Clos (allR allR_iff)
open CertificateChecks.KernelNT44
set_option maxRecDepth 400000
set_option quotPrecheck false

public theorem inv_l : ∀ i < 256, permOK 2688 12 (mask 12) (2688 * 12) (nt44L i) (nt44LI i) = true := by
  intro i hi
  rcases (by omega : i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 192) ∨ 192 ≤ i) with
    h | h | h | h
  · exact (allR_iff _ _ _).1 nt44_inv_l0 i (by omega) (by omega)
  · exact (allR_iff _ _ _).1 nt44_inv_l1 i (by omega) (by omega)
  · exact (allR_iff _ _ _).1 nt44_inv_l2 i (by omega) (by omega)
  · exact (allR_iff _ _ _).1 nt44_inv_l3 i (by omega) (by omega)

end CertificateChecks.KernelNT44.CommGlue
