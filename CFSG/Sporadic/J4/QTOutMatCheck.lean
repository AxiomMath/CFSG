module

public import CFSG.Sporadic.J4.QTOutMatNative
public meta import CFSG.Sporadic.J4.QTOutMatNative
public meta import CFSG.Sporadic.J4.QTRankWitNative
import Certificates.Kernel.J4Q.C4022

public section

namespace CFSG.Sporadic.J4.QT

open CFSG.Sporadic.J4.Native

theorem x0_pow : eqRows (powRows (xRowsOf 1) 23) idRows = true :=
  CertificateChecks.KernelJ4Q.c4022.1

theorem x0_wf : wfRows (xRowsOf 1) = true :=
  CertificateChecks.KernelJ4Q.c4022.2.1

theorem x0_ne : eqRows (xRowsOf 1) idRows = false :=
  CertificateChecks.KernelJ4Q.c4022.2.2

end CFSG.Sporadic.J4.QT
