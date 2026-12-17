module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace CFSG.ComponentClassification.BMCase
open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

public theorem finite_generalLinearGroup : Finite (LinearMap.GeneralLinearGroup (ZMod 2) V) := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective _ DFunLike.coe_injective
  infer_instance

end CFSG.ComponentClassification.BMCase

namespace CFSG

public theorem finite_GL {E W : Type*} [Field E] [Finite E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] : Finite (LinearMap.GeneralLinearGroup E W) := by
  have : Finite W := Module.finite_of_finite E
  have : Finite (Module.End E W) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := W →ₗ[E] W))
  exact Finite.of_injective _ Units.val_injective

end CFSG
