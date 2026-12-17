module

public import CFSG.FeitThompson.Statements.NonconjugateOutsideSigmaStatements
public import CFSG.FeitThompson.Statements.SignalizerTypeStatements

namespace CFSG.FeitThompson
open Subgroup
open _root_.CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem conjSub_eq_conjSubgroup (Y : Subgroup G) (g : G) :
    Prep09.conjSub g Y = Prep08.conjSubgroup Y g := (rfl)

end CFSG.FeitThompson
