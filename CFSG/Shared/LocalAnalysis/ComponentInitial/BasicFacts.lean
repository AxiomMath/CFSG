module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LocalAnalysis.ComponentInitial.BasicFacts
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.LocalAnalysis.ComponentInitial.MatrixExtension
open scoped commutatorElement
variable {K : Type*} [Field K]

public theorem four_charP (hK : Nat.card K = 4) : CharP K 2 :=
  finite_field_prime_power_characteristic Nat.prime_two (k := 2) (by norm_num) hK

end CFSG.LocalAnalysis.ComponentInitial.MatrixExtension
