module

public import CFSG.FeitThompson.Statements.FittingOverlapKappaStatements
public import CFSG.FeitThompson.Statements.SignalizerTypeStatements

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open Subgroup
open CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem prep09_hallCoreIn_eq (M : Subgroup G) : Prep09.hallCoreIn M = hallCoreIn M := by
  rw [Prep09.hallCoreIn_def, hallCoreIn_eq]

end CFSG.FeitThompson.Proofs
