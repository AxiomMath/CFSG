
module


public import CFSG.Sporadic.J4.QT2LocX0KNative
public meta import CFSG.Sporadic.J4.QT2LocX0KNative
public import Certificates.Kernel.J4Q.C4013

public section

namespace CFSG.Sporadic.J4.QT2

theorem chkKOrb_true : chkKOrb = true := by
  have h := CertificateChecks.KernelJ4Q.c4013
  simp only [chkKAll, Bool.and_eq_true] at h
  exact h.1.1.2

end CFSG.Sporadic.J4.QT2
