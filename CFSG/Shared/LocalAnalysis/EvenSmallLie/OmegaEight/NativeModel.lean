module

public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeModelBase
public import Certificates.Kernel.OmegaEight.AutChainAP
import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeModel
import Certificates.Kernel.OmegaEight.Bridge3009

namespace CertificateChecks.KernelO8
open CFSG.KS
open CFSG.KS.Raw
open CFSG.EvenSmallLie.OmegaEight
open CFSG.Monster.B.Co2
set_option maxRecDepth 400000

public theorem rep_AP {j : ℕ} (hj : j < 10) : Rep 360 (unpack 360 9 (AP.S j)) (gen j) := by
  rw [← gen_get hj]
  exact rep_gen hj

end CertificateChecks.KernelO8
