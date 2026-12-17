module

public import CFSG.RankThree.PartOne.KP.SporadicDefs
public import CFSG.Monster.B.Fischer.Fi22Model
public import CFSG.LocalAnalysis.ComponentInitial.AlternatingOuterBound
import CFSG.Shared.Monster.B.Fischer.Fi22Model

public section

namespace CFSG.RankThree.PartOne

open CFSG
open CFSG.Blueprint.NativeSporadic (Carrier)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

theorem sporadicCoprimeRank_Fi22 : SporadicCoprimeRank .Fi22 :=
  sporadicCoprimeRank_of_card_outer_le (k := 2) (by norm_num) ComponentClassification.CatalogueOuterTwoPart.card_outer_fi22.le

end CFSG.RankThree.PartOne
