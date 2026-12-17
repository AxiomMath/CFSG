module

public import CFSG.FeitThompson.Statements.SignalizerTypeStatements
public import CFSG.FeitThompson.Statements.TauThirteenTypeIStatements

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open Subgroup
open CFSG.FeitThompson.Prep05
open CFSG.FeitThompson.Prep09
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem hallCoreOf_eq_hallCoreIn (M : Subgroup G) : hallCoreOf M = Prep09.hallCoreIn M := (rfl)

end CFSG.FeitThompson.Proofs
