module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

namespace CFSG.KC.A8Part

public theorem alt8_fact3 : (Nat.card (alternatingGroup (Fin 8))).factorization 3 = 2 :=
  factorization_eq_of_decomp (b := 2240) Nat.prime_three (card_alt8.trans (by norm_num)) (by norm_num)

end CFSG.KC.A8Part
