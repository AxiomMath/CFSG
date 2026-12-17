module

public import CFSG.Monster.CodeLattice
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
import CFSG.Monster.Code.Bits

namespace CFSG.Monster
open Code

public theorem sum_bitLift_eq (d : Fin 24 → ZMod 2) :
    ∑ i, bitLift (d i) = (hammingNorm d : ℤ) := by
  rw [hammingNorm_eq_sum_val]
  push_cast
  rfl

end CFSG.Monster
