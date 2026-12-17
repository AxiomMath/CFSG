module

public import CFSG.RankThree.Native.SuzFiveDefs
public import CFSG.RankThree.Native.ChainCentralizer
public import CFSG.Monster.B.Mathieu.SylowCore
public import CFSG.Sporadic.SuzOddCore.RestrictDefs
public meta import CFSG.RankThree.Native.SuzFiveDefs
public meta import CFSG.RankThree.Native.ChainCentralizer
public meta import CFSG.Monster.B.Mathieu.SylowCore
public meta import CFSG.Sporadic.SuzOddCore.RestrictDefs
public import CFSG.RankThree.Native.SuzFiveCheckInputs
public import Certificates.Certificate8147

public section

namespace CFSG.RankThree.Native

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Monster.B.Fischer
  CFSG.Monster.B.Mathieu CFSG.Sporadic.SuzOddCore

theorem suzFive_C_check :
    (∀ i < 6, suzFiveCCheck (suzFiveCArrs i) (suzFiveLineArr i) (suzFiveCCert i)
      suzFiveCentOrders[i]! = true) :=
  Certificates.certificate8147.2.1

theorem suzFive_pairs_check : ∀ i < 6, suzFivePairsCheck i = true :=
  Certificates.certificate8147.2.2.2.2.2.2.2.2.1

theorem suzFive_orbit_check :
    ∀ i < 6, suzFiveOrbitCheck (suzFiveDArrs i) suzFiveOrbits[i]! suzFiveOrbits[i]!.length
      suzFiveDerivedOrders[i]! (suzFiveOrbitCert i) = true :=
  Certificates.certificate8147.2.2.2.2.2.2.2.2.2.1

theorem suzFive_graph_check :
    ∀ i < 6, suzFiveGraphCheck (suzFiveLineArr i) suzFiveInit[i]! suzFiveSteps[i]! = true :=
  Certificates.certificate8147.2.2.2.2.2.2.2.2.2.2

end CFSG.RankThree.Native
