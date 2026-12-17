module

import Certificates.Kernel.OmegaEight.Dict3851Checks
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NSplitSylowData

public section

namespace CFSG.EvenSmallLie.OmegaEight.NSplit

open CFSG.EvenSmallLie.OmegaEight.Stage1


theorem dictCheck_plus : dictCheck .plus = true := CertificateChecks.KernelO8.Dict.cert3851.1

theorem dictCheck_minus : dictCheck .minus = true := CertificateChecks.KernelO8.Dict.cert3851.2

end CFSG.EvenSmallLie.OmegaEight.NSplit
