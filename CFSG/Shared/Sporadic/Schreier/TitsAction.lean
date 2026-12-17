module

public import CFSG.Sporadic.Schreier.TitsAction
public import Certificates.Kernel.SporSch.Tits.Action2262

namespace CertificateChecks.KernelTwoF4Lie
open CFSG.Sporadic.Schreier.Tits
open CertificateChecks.KernelSporSch.TitsAction
open CertificateChecks.KernelSporSch
open scoped Pointwise
set_option maxRecDepth 400000

public theorem lpK_eq (v : Fin 2925) {k : ℕ} (hk : k < 3) : lpK (3 * v + k) = titsLinePt v k := by
  rw [titsLinePt_val v hk, lp_get (by omega)]

end CertificateChecks.KernelTwoF4Lie
