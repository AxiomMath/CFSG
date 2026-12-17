module
public import CFSG.Walter.Bender1970.S1.ZJ
public import CFSG.Walter.Bender1970.S2.AutJR
public import CFSG.Walter.Bender1970.S2.AutOdd
public import CFSG.Walter.Bender1970.S38.PSL2Odd
public import CFSG.Walter.Bender1970.S5.Final


public section

namespace CFSG.Walter

theorem not_benderCounterexample
    (G : Type) [Group G] [Finite G] : ¬ BenderCounterexample G :=
  fun hG => hG.false

theorem benderHyp :
    BenderHyp :=
  benderHyp_of_forall_not_benderCounterexample not_benderCounterexample

end CFSG.Walter
