module

public import CFSG.Open.StatedDefs
import CFSG.Adapters.StatedClassicalOrders

namespace CFSG.Open.StatedAPI
variable {X : Type} [Group X]

public theorem card_of_statedClassicalModel_psl_three_four (h : StatedClassicalModel X .PSL 3 2 2) :
    Nat.card X = 20160 := by
  rw [card_of_statedClassicalModel_psl (by norm_num) h]
  decide

end CFSG.Open.StatedAPI
