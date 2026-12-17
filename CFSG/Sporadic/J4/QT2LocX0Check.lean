module

public import CFSG.Sporadic.J4.QT2LocX0Native
public meta import CFSG.Sporadic.J4.QT2LocX0Native
public import CFSG.Sporadic.J4.QT2LocX0CheckInputs
import Certificates.Kernel.J4Q.C4027

public section

namespace CFSG.Sporadic.J4.QT2

theorem chkX0Gens_true : chkX0Gens = true := by
  have h := CertificateChecks.KernelJ4Q.c4027
  simp only [chkX0All, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem chkX0Orb_true : chkX0Orb = true := by
  have h := CertificateChecks.KernelJ4Q.c4027
  simp only [chkX0All, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem chkX0Conj_true : chkX0Conj = true := by
  have h := CertificateChecks.KernelJ4Q.c4027
  simp only [chkX0All, Bool.and_eq_true] at h
  exact h.1.1.2

theorem chkX0Pts_true : chkX0Pts = true := by
  have h := CertificateChecks.KernelJ4Q.c4027
  simp only [chkX0All, Bool.and_eq_true] at h
  exact h.2

end CFSG.Sporadic.J4.QT2
