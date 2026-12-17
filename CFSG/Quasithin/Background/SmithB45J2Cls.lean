module

public import CFSG.Assembly.Defs
import Certificates.Kernel.SporSch.Pair.J2OddMain
public import CFSG.Sporadic.Schreier.PairJ2CertBase
public import CFSG.ThirdParty.BrauerInduction.Background.Group.PRegularClass

public section

namespace CFSG.Quasithin.J2Cls

open CFSG.Sporadic.Schreier

theorem orderOf_mem_of_isPRegular (g : ↥j2P)
    (hg : IsPRegular 2 g) : orderOf g ∈ [1, 3, 5, 7, 15] :=
  CertificateChecks.KernelSporSch.PJ2C260410G.j2OddFacts.1 g hg

theorem card_pRegularClass_j2P :
    Fintype.card (PRegularClass 2 ↥j2P) ≤ 10 :=
  CertificateChecks.KernelSporSch.PJ2C260410G.j2OddFacts.2

end CFSG.Quasithin.J2Cls
