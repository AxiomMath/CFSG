module

public import Certificates.Data.CFSGNative.SectionRank.TitsChain
public meta import CFSG.Sporadic.Schreier.TitsData
public meta import CFSG.Sporadic.Schreier.TitsArrays
public meta import CFSG.Sporadic.Schreier.TitsBasic
public meta import Certificates.Data.CFSGNative.Schreier.Check
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Chain
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Data
public meta import Certificates.Data.CFSGNative.SectionRank.TitsChain
public import CFSG.Sporadic.Schreier.TitsGraphCheckInputs
import Certificates.Kernel.SporSch.Tits.Graph2265

public section

namespace CFSG.Sporadic.Schreier.Tits

open CFSG.Certificates.Native CFSG.Monster.B.Co2.Native

theorem titsRefine_check :
    (∀ i < 7, refineOK i (stableColor i) = true) ∧
    ((stableColor 6).toList.mergeSort fun a b => decide (a ≤ b)).Pairwise (· < ·) :=
  CertificateChecks.KernelSporSch.TitsGraph.facts.2

end CFSG.Sporadic.Schreier.Tits
