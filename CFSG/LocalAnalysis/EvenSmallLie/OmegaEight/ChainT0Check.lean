module

import Certificates.Kernel.OmegaEight.T0
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainT0Data

public section

namespace CFSG.EvenSmallLie.OmegaEight.Chain


theorem wordsCheck_spec : wordsCheck = true := CertificateChecks.KernelO8.cert3494.1

theorem uIdxCheck_spec : uIdxCheck = true := CertificateChecks.KernelO8.cert3494.2.1

theorem e0Check_spec : e0Check = true := CertificateChecks.KernelO8.cert3494.2.2.1

theorem t0Check_spec : t0Check = true := CertificateChecks.KernelO8.cert3494.2.2.2

end CFSG.EvenSmallLie.OmegaEight.Chain
