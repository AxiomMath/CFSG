module

public import CFSG.Open.PGLModelDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Models.PGLOrders
import CFSG.RankThree.PartTwo.Sec6.Statements

namespace CFSG.RankThree.PartTwo.Sec21.Item228InspProof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projSL projSU projSp)
open CFSG.Assembly (IsElemAbelian)

public theorem card_projSU_five_two_two : Nat.card (projSU 5 2 2) = 2 ^ 20 * 50968125 :=
  CFSG.PGLModel.card_projSU_five_four.trans (by norm_num)

end CFSG.RankThree.PartTwo.Sec21.Item228InspProof
