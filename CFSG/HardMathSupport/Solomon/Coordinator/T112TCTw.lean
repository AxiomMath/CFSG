module

public import CFSG.HardMathSupport.Solomon.Coordinator.T112TCHolds
public import CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.TableComplete
import CFSG.Shared.RankThree.PartTwo.Sec4.Census.Item44TwoCoverList

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

section Certs


theorem tables112Types_of_tw
    (hTw : CFSG.HardMathSupport.Timmesfeld.Tables.T1b.E6RankLowerTw) : Tables112Types :=
  tables112Types_of_multipliers
    (Timmesfeld.Coordinator.sporadicMultipliers_of_census
      CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.sporadicMultipliers_holds) hTw

end Certs

end CFSG.HardMathSupport.Solomon.Coordinator
