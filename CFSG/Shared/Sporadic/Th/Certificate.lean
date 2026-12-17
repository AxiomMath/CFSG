module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Open.MonsterDefs
import CFSG.Sporadic.Th.Certificate

namespace CFSG.Monster.Existence
open CFSG.Blueprint.NativeSporadic

public theorem natCard_Th_eq_monsterThOrder :
    Nat.card Th = CFSG.Open.monsterThOrder := by
  rw [Nat.card_congr CFSG.Sporadic.Th.thEquivJ.toEquiv, CFSG.Sporadic.Th.Max3.natCard_J]
  norm_num [CFSG.Open.monsterThOrder]

end CFSG.Monster.Existence
