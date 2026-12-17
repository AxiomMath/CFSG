module

public import CFSG.LieType.Steinberg.PartB
import CFSG.LocalAnalysis.ComponentInitial.CentralSL2Semilinear

namespace CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2
open CFSG.LieType.Steinberg
variable {k : Type*} [Field k]

public theorem sl2_closure_eq_top :
    Subgroup.closure (Set.range (sl2Upper : k → Matrix.SpecialLinearGroup (Fin 2) k) ∪
      Set.range (sl2Lower : k → Matrix.SpecialLinearGroup (Fin 2) k)) = ⊤ :=
  CFSG.LocalAnalysis.ComponentInitial.sl2_closure_upper_lower (K := k)

end CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2
