module

public import CFSG.FeitThompson.Statements.SigmaNormalizerTauStatements
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.FeitThompson.OppositeSupportingKernelNormBound
open CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem satSet_eq_conjugatesOfSet (A : Set G) : satSet A = Group.conjugatesOfSet A := by
  rw [conjugatesOfSet_eq_iUnion]; rfl

end CFSG.FeitThompson.OppositeSupportingKernelNormBound
