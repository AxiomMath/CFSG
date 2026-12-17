module

public import CFSG.LocalAnalysis.AGL81I.Section3.Sp43.CodeSound

namespace CFSG.KC.Sp43K
open CFSG.Sp43

public theorem ix_lt' (a : Fin 2 ⊕ Fin 2) : ix a < 4 := by
  rcases a with i | i <;> simp only [ix] <;> omega

end CFSG.KC.Sp43K
