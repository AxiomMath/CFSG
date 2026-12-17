module

import Certificates.Kernel.OmegaEight.C3850
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NSplitData

public section

namespace CFSG.EvenSmallLie.OmegaEight.NSplit

open CFSG.EvenSmallLie.OmegaEight.Stage1


theorem nsSplitCheck_plus :
    ∃ Y : Array ℕ, splitTest .plus (29 * nM .plus) (fmMat .plus) (iotaMat .plus) Y = true :=
  CertificateChecks.KernelO8.C3850.c3850.2.2.2.2.2.2.2.2.2.2.2.1

theorem nsSplitCheck_minus :
    ∃ Y : Array ℕ, splitTest .minus (29 * nM .minus) (fmMat .minus) (iotaMat .minus) Y = true :=
  CertificateChecks.KernelO8.C3850.c3850.2.2.2.2.2.2.2.2.2.2.2.2

end CFSG.EvenSmallLie.OmegaEight.NSplit
