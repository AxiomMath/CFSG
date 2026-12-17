module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace CFSG
open Module
variable {k : Type*} [Field k] {S : Type*} [AddCommGroup S] [Module k S] [Finite k] [FiniteDimensional k S]

omit [FiniteDimensional k S] in
public theorem finite_endUnits [FiniteDimensional k S] : Finite (Module.End k S)ˣ := by
  have : Finite S := Module.finite_of_finite k
  have : Finite (Module.End k S) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := Module.End k S))
  exact Finite.of_injective _ Units.val_injective

end CFSG
