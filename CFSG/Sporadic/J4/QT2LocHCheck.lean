module

public import CFSG.Sporadic.J4.QT2LocHNative
public meta import CFSG.Sporadic.J4.QT2LocHNative
public meta import Std.Data.HashSet
public import Std.Data.HashSet
import Certificates.Kernel.J4Q.C4007

public section

namespace CFSG.Sporadic.J4.QT2

theorem chkCaseI_true : ∀ k ∈ [1, 2, 3, 4], chkCaseI k = true := by
  have h := CertificateChecks.KernelJ4Q.c4007
  simp only [chkAll, Bool.and_eq_true] at h
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2

theorem chkCaseII_true : ∀ k ∈ [1, 2, 3, 4], chkCaseII k = true := by
  have h := CertificateChecks.KernelJ4Q.c4007
  simp only [chkAll, Bool.and_eq_true] at h
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

end CFSG.Sporadic.J4.QT2
