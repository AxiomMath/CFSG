module

public import CFSG.FeitThompson.Statements.NonconjugateOutsideSigmaStatements
public import CFSG.FeitThompson.Statements.SignalizerTypeStatements

namespace CFSG.FeitThompson.Proofs
open Subgroup
open CFSG.FeitThompson
open CFSG.FeitThompson
open CFSG.FeitThompson.Prep08
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem conjSub_eq_conjSubgroup (g : G) (Y : Subgroup G) :
    Prep09.conjSub g Y = conjSubgroup Y g := rfl

end CFSG.FeitThompson.Proofs
