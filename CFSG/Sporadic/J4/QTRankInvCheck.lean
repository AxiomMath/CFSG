module

public import CFSG.Sporadic.J4.QTRankInvNative
public meta import CFSG.Sporadic.J4.QTRankInvNative
import Certificates.Kernel.J4Q.C4025

public section

namespace CFSG.Sporadic.J4.QT

theorem invData_cover :
    ∀ e < 1024, isInvE e = true → ∃ x ∈ invData, x.1 = e :=
  CertificateChecks.KernelJ4Q.c4025.2.1

end CFSG.Sporadic.J4.QT
