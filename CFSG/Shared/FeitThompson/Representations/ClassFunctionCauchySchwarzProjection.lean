module

public import CFSG.FeitThompson.Representations.ClassFunctionCauchySchwarzProjection
public import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms

namespace CFSG.FeitThompson
open CauchySchwarzProjection
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Fintype G]

public theorem CauchySchwarzProjection.classFunInner_eq_cfInner (f h : G → ℂ) :
    classFunInner f h = cfInner f h := by
  rw [classFunInner_apply, cfInner_def, Nat.card_eq_fintype_card]

end CFSG.FeitThompson
