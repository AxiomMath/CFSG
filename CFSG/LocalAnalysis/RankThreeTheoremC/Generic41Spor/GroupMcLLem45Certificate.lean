module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.GroupFacts
import Certificates.Kernel.MaxD2.McLP.Lem45Glue

public section
namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

theorem mcl_gfree_certified : ExtraFacts IsMcLType 5 McLShape :=
  mcl_gfree CertificateChecks.KernelMaxD2.McLP.mcl_lem45

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
