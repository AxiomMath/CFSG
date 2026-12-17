module

public import CFSG.HardMathSupport.Timmesfeld.Tables.Census.Sporadic
public import CFSG.Sporadic.Bridge.Catalogue
import CFSG.Shared.Sporadic.Bridge.BBound

public section

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census

theorem sporadicLocalCensus_holds
    : SporadicLocalCensus :=
  sporadicLocalCensus_of_bridges (hB := RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group)

end CFSG.HardMathSupport.Timmesfeld.Tables.Census
