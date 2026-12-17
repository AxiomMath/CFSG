module

import Certificates.Kernel.OmegaEight.SM3870
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.SpBranchSData

public section

namespace CFSG.EvenSmallLie.OmegaEight.SpBranch

theorem sRange_check : sRangeCheck = true :=
  CertificateChecks.KernelO8.SM3870.cert3870.1

theorem sAssoc_check : sAssocCheck = true :=
  CertificateChecks.KernelO8.SM3870.cert3870.2.1

theorem sUnit_check : sUnitCheck = true :=
  CertificateChecks.KernelO8.SM3870.cert3870.2.2.1

theorem sAct_check : sActCheck = true :=
  CertificateChecks.KernelO8.SM3870.cert3870.2.2.2

end CFSG.EvenSmallLie.OmegaEight.SpBranch
