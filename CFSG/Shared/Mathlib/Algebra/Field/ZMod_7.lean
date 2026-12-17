module

public import CFSG.ClassicalGroups.Orthogonal.Eichler
public import Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Field.ZMod

namespace CFSG.LargeExtraspecial.AS35YR
open Module
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {q : QuadraticForm (ZMod 2) V}

public theorem siegel_mul_self {u w : V} (huw : polar q u w = 0) :
    eichler q u w * eichler q u w = 1 := by
  rw [eichler_mul huw huw, f2_add_self, eichler_zero_right]

end CFSG.LargeExtraspecial.AS35YR
