module

import Certificates.Kernel.LocalComp.Weyl3190
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.WeylAGLData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Weyl

theorem agl_frames (a b d e : Fin 8) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (he : (planeThrough a b d).testBit e = false) :
    ∃ τ ∈ Subgroup.closure frameGens, τ 0 = a ∧ τ 1 = b ∧ τ 2 = d ∧ τ 4 = e :=
  CertificateChecks.KernelLC.W3190.cert3190.1 a b d e hab had hbd he

theorem frame16_check : frame16Check = true :=
  CertificateChecks.KernelLC.W3190.cert3190.2

end CFSG.EvenSmallLie.OmegaEight.Weyl
