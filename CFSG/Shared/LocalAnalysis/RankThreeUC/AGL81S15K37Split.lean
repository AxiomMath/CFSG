module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15K37Split
import CFSG.Open.GLADefs

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K37H
open CFSG.LocalAnalysis.RankThreeUC.S15.K37
variable {X : Type} [Group X] [Finite X]

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.K37.K37Setting.isPGroup_center {K E S : Subgroup X} (h : K37Setting X K E S) :
    IsPGroup 3 (Subgroup.center ↥K) :=
  HardMathSupport.Solomon.LocalBalance.Lemma55Ns.t4_isPGroup_center Nat.prime_three
    h.core

end CFSG.LocalAnalysis.RankThreeUC.S15.K37H
