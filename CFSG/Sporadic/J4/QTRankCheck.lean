module

public import CFSG.Sporadic.J4.QTRankNative
public meta import CFSG.Sporadic.J4.QTRankNative
import Certificates.Kernel.J4Q.C4024

public section

namespace CFSG.Sporadic.J4.QT

theorem tabL_nodup : tabL.Nodup :=
  CertificateChecks.KernelJ4Q.c4024.1

theorem tabL_ok : ∀ t ∈ tabL, lenOK t = true :=
  CertificateChecks.KernelJ4Q.c4024.2.1

theorem idT_mem : idT ∈ tabL :=
  CertificateChecks.KernelJ4Q.c4024.2.2.1

theorem tabL_closed : ∀ t ∈ tabL, ∀ i < 4,
    compT t (kTab i) ∈ tabL ∧ compT t (kInvTab i) ∈ tabL :=
  CertificateChecks.KernelJ4Q.c4024.2.2.2.1

theorem kTab_ok :
    ∀ i < 4, lenOK (kTab i) = true ∧ lenOK (kInvTab i) = true :=
  CertificateChecks.KernelJ4Q.c4024.2.2.2.2.1

theorem fixCount_le :
    ∀ t ∈ tabL, compT t t = idT → t ≠ idT → fixCount t ≤ 128 :=
  CertificateChecks.KernelJ4Q.c4024.2.2.2.2.2.1

theorem tabL_length : tabL.length = 1024 :=
  CertificateChecks.KernelJ4Q.c4024.2.2.2.2.2.2.1

theorem kWords_letters :
    ∀ i < 4, ∀ ℓ ∈ kWords.getD i [], ℓ ∈ letters :=
  CertificateChecks.KernelJ4Q.c4024.2.2.2.2.2.2.2.1

theorem letterTab_ok : ∀ ℓ ∈ letters, lenOK (letterTab ℓ) = true :=
  CertificateChecks.KernelJ4Q.c4024.2.2.2.2.2.2.2.2.1

end CFSG.Sporadic.J4.QT
