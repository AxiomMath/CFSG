module

public import CFSG.Sporadic.J4.QT2LocVLNative
public meta import CFSG.Sporadic.J4.QT2LocVLNative
public meta import Std.Data.HashSet
public import Std.Data.HashSet
import Certificates.Kernel.J4Q.C4011

public section

namespace CFSG.Sporadic.J4.QT2

theorem chkVlLifts_true : chkVlLifts = true := by
  have h := CertificateChecks.KernelJ4Q.c4011
  simp only [chkVlAll, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem chkVlGroups_true : chkVlGroups = true := by
  have h := CertificateChecks.KernelJ4Q.c4011
  simp only [chkVlAll, Bool.and_eq_true] at h
  exact h.1.2

end CFSG.Sporadic.J4.QT2
