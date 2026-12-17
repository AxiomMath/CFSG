module

public import CFSG.CGT.PushingUpLit.Defs
import CFSG.CGT.PushingUpLit.BlocksCommuteDefs
import CFSG.CGT.PushingUpLit.NineChoiceJ

namespace CFSG.CGT.PushingUpLit.EightOneFinal
open CFSG
open CFSG.RankThree.PartOne
variable {G : Type} [Group G] [Finite G]

public theorem oTwoIn_le_of_isSylowOf {L P : Subgroup G} (hP : IsSylowOf 2 P (centralizerModCore L)) :
    oTwoIn L ≤ P :=
  Nine.le_of_isSylowOf_of_normal hP (SixThree.isPGroup_oTwoIn L)
    (Glue.oTwoIn_le_centralizerModCore L)
    ((EightOneWindow.centralizerModCore_le_normalizer L).trans
      (ThreeFromEight.normalizer_le_normalizer_oTwoIn L))

end CFSG.CGT.PushingUpLit.EightOneFinal
