module

public import CFSG.Sporadic.J4.QT2ANative
public meta import CFSG.Sporadic.J4.QT2ANative
import Certificates.Kernel.J4Q.C4000

public section

namespace CFSG.Sporadic.J4.QT2A

theorem chkYr5_true : chkYr (y5R ()) 5 = true :=
  CertificateChecks.KernelJ4Q.c4000.2.2.1

theorem chkYr7_true : chkYr (y7R ()) 7 = true :=
  CertificateChecks.KernelJ4Q.c4000.2.2.2.1

theorem chkYr11_true : chkYr (y11R ()) 11 = true :=
  CertificateChecks.KernelJ4Q.c4000.2.2.2.2.1

theorem chkNotQz5_true : chkNotQzPow (y5R ()) 5 = true :=
  CertificateChecks.KernelJ4Q.c4000.2.2.2.2.2.2.2.1

theorem chkNotQz7_true : chkNotQzPow (y7R ()) 7 = true :=
  CertificateChecks.KernelJ4Q.c4000.2.2.2.2.2.2.2.2.1

theorem chkNotQz11_true : chkNotQzPow (y11R ()) 11 = true :=
  CertificateChecks.KernelJ4Q.c4000.2.2.2.2.2.2.2.2.2.1

end CFSG.Sporadic.J4.QT2A

end

namespace CFSG.KC.J4TreeCol
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT2A
set_option maxRecDepth 400000

public theorem g5_getL {m : ℕ} (hm : m < 3) : (g5Mats ())[m]? = (locMats ())[m]? := by
  unfold g5Mats
  have hl : (locMats ()).size = 3 := CertificateChecks.KernelJ4Q.matFacts.locSize
  exact Array.getElem?_append_left (by rw [hl]; exact hm)

end CFSG.KC.J4TreeCol

namespace CertificateChecks.KernelJ4Cov3
open CFSG
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT2A

public theorem g5_getB (m : ℕ) : (g5Mats ())[m + 3]? = baseMats[m]? := by
  unfold g5Mats
  have hl : (locMats ()).size = 3 := CertificateChecks.KernelJ4Q.matFacts.locSize
  rw [Array.getElem?_append_right (by omega), hl, Nat.add_sub_cancel]

end CertificateChecks.KernelJ4Cov3

namespace CertificateChecks.KernelJ4Cov3
open CFSG
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT2A

public theorem g5i_getB (m : ℕ) : (g5Invs ())[m + 3]? = baseInvs[m]? := by
  unfold g5Invs
  have hl : (locInvs ()).size = 3 := by
    have := CertificateChecks.KernelJ4Q.matFacts.locSize
    simpa [locInvs] using this
  rw [Array.getElem?_append_right (by omega), hl, Nat.add_sub_cancel]

end CertificateChecks.KernelJ4Cov3

namespace CFSG.KC.J4TreeCol
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT2A
set_option maxRecDepth 400000

public theorem g5i_getL {m : ℕ} (hm : m < 3) : (g5Invs ())[m]? = (locInvs ())[m]? := by
  unfold g5Invs
  have hl : (locInvs ()).size = 3 := by
    have := CertificateChecks.KernelJ4Q.matFacts.locSize
    simpa [locInvs] using this
  exact Array.getElem?_append_left (by rw [hl]; exact hm)

end CFSG.KC.J4TreeCol
