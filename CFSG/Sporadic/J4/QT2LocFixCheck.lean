module

public import CFSG.Sporadic.J4.QT2LocFixNative
public meta import CFSG.Sporadic.J4.QT2LocFixNative
import Certificates.Kernel.J4Q.C4005

public section

namespace CFSG.Sporadic.J4.QT2

theorem chkFix2B_true : chkFix2B = true :=
  CertificateChecks.KernelJ4Q.c4005.1

theorem chkFix2A_true : chkFix2A = true :=
  CertificateChecks.KernelJ4Q.c4005.2

end CFSG.Sporadic.J4.QT2
