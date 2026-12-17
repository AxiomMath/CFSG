module

public import CFSG.LocalAnalysis.EvenSmallLie.UnitarySix.YamadaNativeData
public meta import CFSG.LocalAnalysis.EvenSmallLie.UnitarySix.YamadaNativeData
import Certificates.Kernel.UnitarySix.Yamada

public section

namespace CFSG.EvenSmallLie.UnitarySix.Yamada

theorem comm_check :
    commCheck = true :=
  CertificateChecks.KernelU6.cert3000.1

theorem trans_check :
    transCheck = true :=
  CertificateChecks.KernelU6.cert3000.2

end CFSG.EvenSmallLie.UnitarySix.Yamada
