
module


public import CFSG.Sporadic.Schreier.J4SProfile
public meta import CFSG.Sporadic.Schreier.J4SProfile
public import CFSG.Sporadic.Schreier.J4SFrattiniBase
import Certificates.Kernel.SporSch.J4S.Profile

public section

namespace CFSG.Sporadic.J4Schreier

open CFSG.Sporadic.SmallF2

theorem kfun_lt : ∀ e < 1024, ∀ n < 2048, kfun n e < 5 :=
  CertificateChecks.KernelSporSch.J4Profile.facts.1

theorem profCount_eq : ∀ b < 32, ∀ j < 5, profCount b j = (profTable[b]!)[j]! :=
  CertificateChecks.KernelSporSch.J4Profile.facts.2.1

theorem profTable_unique :
    ∀ a ∈ [5, 6, 7, 8, 17], ∀ b < 32, profTable[b]! = profTable[a]! → b = a :=
  CertificateChecks.KernelSporSch.J4Profile.facts.2.2.2.2.1

theorem profTable_size : profTable.size = 32 ∧ ∀ b < 32, (profTable[b]!).size = 5 :=
  CertificateChecks.KernelSporSch.J4Profile.facts.2.2.2.2.2.1

end CFSG.Sporadic.J4Schreier
