module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Monster.AxisCount.BabySetup
import CFSG.Monster.Existence.DLevelRank

namespace CFSG.ComponentClassification.CatLeaf
open CFSG
open CFSG.Blueprint

public theorem card_nativeB' : Nat.card NativeSporadic.B = 4154781481226426191177580544000000 :=
  Monster.Existence.card_Cbar_eq_card_B.symm.trans Monster.AxisCount.Baby.natCard_Cbar

end CFSG.ComponentClassification.CatLeaf
