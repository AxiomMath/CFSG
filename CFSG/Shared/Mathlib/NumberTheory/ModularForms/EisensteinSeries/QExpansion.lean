module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Transvection.Basic
import CFSG.Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

namespace CFSG.GF2Type.Smith1979.Case2.Sp
open Module
open scoped commutatorElement Pointwise
variable {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X]

omit [FiniteDimensional (ZMod 2) X] in
public theorem transvection_inv {φ : Module.Dual (ZMod 2) X} {c : X} (h : φ c = 0) :
    (LinearEquiv.transvection h)⁻¹ = LinearEquiv.transvection h :=
  inv_eq_of_mul_eq_one_right (transvection_mul_self h)

end CFSG.GF2Type.Smith1979.Case2.Sp
