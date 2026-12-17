module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Sporadic.HNSchreier.FullAut

namespace CFSG.RankThree.PartOne.SPOR
open CFSG
open CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem card_outer_HN :
    Nat.card (Outer (NativeSporadic.Carrier .HN)) = 2 :=
  CFSG.Sporadic.HNSchreier.card_outer_HN

end CFSG.RankThree.PartOne.SPOR
