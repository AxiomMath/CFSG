module

public import CFSG.Sporadic.SmallOddCore.HSData
public import CFSG.Sporadic.Schreier.PairHSCheck
public meta import CFSG.Sporadic.SmallOddCore.HSData
public meta import CFSG.Sporadic.Schreier.PairHSCheck
public import CFSG.Sporadic.SmallOddCore.HSCheckInputs
public import Certificates.Certificate2272

public section

namespace CFSG.Sporadic.SmallOddCore

open CFSG.Sporadic.Th.Native CFSG.Sporadic.SmallOddCore.Native CFSG.Sporadic.Schreier
open CFSG.Sporadic.Schreier.Native Subgroup
open CFSG.Monster.B.Co2.Native

theorem hs_u_facts :
    hsU ^ 2 = 1 ∧ hsU ≠ 1 ∧ hsU ∉ hsP ∧ ∀ p ∈ hsP, hsU * p * hsU⁻¹ ∈ hsP :=
  Certificates.certificate2272.2.2.1

theorem hs_sylow_facts : hsS ≤ hsR ∧ Nat.card hsS = 1024 :=
  Certificates.certificate2272.2.2.2.2.1

theorem hs_sylowGens_permOK :
    ∀ T ∈ hsSylowGenTbls, permOK 3850 T = true :=
  Certificates.certificate2272.2.2.2.2.2.2.2

end CFSG.Sporadic.SmallOddCore
