module

public import Init.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred

namespace CFSG.Quasithin.SimsF5

public theorem mono_castSucc_ne_five (a : Fin 5) : Fin.castSucc a ≠ 5 := Fin.castSucc_ne_last a

end CFSG.Quasithin.SimsF5
