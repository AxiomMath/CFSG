module

public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeClasses
public import Certificates.Kernel.OmegaEight.Arr3009K
import Certificates.Kernel.OmegaEight.Bridge3009

namespace CertificateChecks.KernelO8
open CFSG.KS
open CFSG.KS.Raw
open CFSG.EvenSmallLie.OmegaEight
open CFSG.Monster.B.Co2
set_option maxRecDepth 400000

public theorem rep_main {t : ℕ} (ht : t < 5) : Rep 360 (unpack 360 9 (mainK t)) (mainPerm t) := by
  rw [← (main_ok ht).1]
  exact (mainPerm_spec ht).1

end CertificateChecks.KernelO8
