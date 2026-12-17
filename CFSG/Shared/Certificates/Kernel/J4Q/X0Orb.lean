module

public import CFSG.Sporadic.J4.QTRankNative
public import Certificates.Kernel.J4Q.IsetBase
import CFSG.Certificates.Kernel.J4Q.RepConjClos
import CFSG.Certificates.Kernel.J4Q.RepPack
import Certificates.Kernel.J4Q.IsetChk
import Certificates.Kernel.J4Q.X0Orb

namespace CertificateChecks.KernelJ4Q
open CFSG.KC.J4Q
open CFSG.Sporadic.J4.QT
set_option maxRecDepth 400000

public theorem idT_U : idT = unpackP idP := beq_iff_eq.1 (by quickRfl)

end CertificateChecks.KernelJ4Q
