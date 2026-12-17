module

public import CFSG.FeitThompson.Statements.KappaResidualCoreStatements
public import CFSG.FeitThompson.Statements.NonconjugateOutsideSigmaStatements

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem conjBy_eq_conjSubgroup (Y : Subgroup G) (g : G) :
    conjBy Y g = Prep08.conjSubgroup Y g := (rfl)

end CFSG.FeitThompson.Proofs
