module

public import CFSG.FeitThompson.Statements.FittingOverlapKappaStatements
public import CFSG.FeitThompson.Statements.TauThirteenTypeIStatements

namespace CFSG.FeitThompson.PairedFullSupportFieldAction
open Subgroup
open CFSG.FeitThompson.Prep05
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {G : Type u} [Group G]

public theorem hallCoreIn_eq_hallCoreOf (M : Subgroup G) :
    CFSG.FeitThompson.hallCoreIn M = CFSG.FeitThompson.Prep05.hallCoreOf M := (rfl)

end CFSG.FeitThompson.PairedFullSupportFieldAction
