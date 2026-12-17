module

public import CFSG.CGT.Timmesfeld75.Statements
import CFSG.CGT.A8S.Final
import CFSG.CGT.M24S.Main
import CFSG.CGT.Timmesfeld75.FinalNodeRest

namespace CFSG.RankThree.PartTwo.Sec19.SolSeven

public theorem nodeStatement_holds :
    CFSG.CGT.Timmesfeld75.NodeStatement :=
  CFSG.CGT.Timmesfeld75.node_final_rest ⟨CFSG.CGT.A8S.a8SylowInput, CFSG.CGT.M24S.m24SylowInput⟩

end CFSG.RankThree.PartTwo.Sec19.SolSeven
