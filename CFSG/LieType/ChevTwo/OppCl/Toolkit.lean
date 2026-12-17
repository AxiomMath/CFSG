module

public import CFSG.LieType.ChevTwo.OppCl.Defs
public import CFSG.LieType.ChevTwo.Defs
public import CFSG.LieType.BorelTits.OrthogonalSingular
import CFSG.LieType.ChevTwo.OppositeFixedExcBase
import CFSG.LieType.ChevTwo.OppCl.ToolkitAutLift
import CFSG.LieType.ChevTwo.OppCl.ToolkitAssembly
import CFSG.LieType.ChevTwo.OppCl.ToolkitSwap
import CFSG.LieType.ChevTwo.OppCl.ToolkitFixCoset
import CFSG.LieType.ChevTwo.OppCl.ToolkitFlagFix
import CFSG.LieType.ChevTwo.OppCl.ToolkitFlagSing

public section

namespace CFSG.LieType.ChevTwo.OppCl

open CFSG.Open CFSG.LieType.BorelTits

section Generic

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
variable {H K : Type} [Group H] [Group K]

theorem oppositeFixed_of_mulEquiv {K' : Type} [Group K'] (e : K ≃* K') (h : OppositeFixed K) :
    OppositeFixed K' := CFSG.LieType.ChevTwo.oppositeFixed_of_mulEquiv e.symm h

end Generic

section Toolkit

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

variable {H : Type} [Group H]

end Toolkit

end CFSG.LieType.ChevTwo.OppCl
