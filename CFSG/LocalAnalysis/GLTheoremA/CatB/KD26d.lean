module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.U38SylowSound
import Certificates.Kernel.U38Q.Glue

public section

namespace CFSG.LocalAnalysis.GLTheoremA.CatB


theorem kd26d_holds : CFSG.LocalAnalysis.GLTheoremA.KD26d :=
  kd26d_of_u38MeetsX
    (u38MeetsX_of_sylow (u38SylowMeetsX_of_check CertificateChecks.KernelU38Q.sylow_true))

end CFSG.LocalAnalysis.GLTheoremA.CatB
