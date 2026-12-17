module

public import CFSG.Blueprint.Chevalley
public import CFSG.Foundations.Basic
import CFSG.LieType.Chevalley.AdjointCenter
import CFSG.LieType.Simplicity.Exceptional

namespace CFSG.SignalizerFunctorTheorem.NonLocalExc
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped Pointwise
variable {τ : Tag}

public theorem isSimpleGroup_adjointGroup_of_quasisimple
    {k : Type} [Field k] [Finite k]
    (hq : IsQuasisimple ↥(adjointGroup τ k)) : IsSimpleGroup ↥(adjointGroup τ k) := by
  have hZ : Subgroup.center ↥(adjointGroup τ k) = ⊥ := center_adjointGroup_eq_bot
  exact CFSG.LieType.Simplicity.isSimpleGroup_of_mulEquiv hq
    ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm

end CFSG.SignalizerFunctorTheorem.NonLocalExc
