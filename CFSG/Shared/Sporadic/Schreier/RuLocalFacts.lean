module

public import CFSG.Sporadic.Schreier.RuDefs
import CFSG.Sporadic.Schreier.RuLocalFacts

namespace CFSG.Sporadic.RuSchreier

public theorem card_ruP :
    Nat.card ruP = 145926144000 := by
  have h : Nat.card ruChainJoin.originalSubgroup = _ := ruChain_card ruChainJoin_check.1
  rw [ruChainJoin_check.2.1, ruChainJoin_sub, ← ruP_eq_sup] at h
  exact h

end CFSG.Sporadic.RuSchreier
