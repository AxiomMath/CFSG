module

public import CFSG.LinearAlgebra.BinaryReflectionNormalizer

public noncomputable section

namespace CFSG.LinearAlgebra.SteinbergBQ

open Module QuadraticMap
open TauCeti.QuadraticMap (orthogonalGroup)

variable {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y]

theorem linearIndependent_pair_of_polar (q : QuadraticForm (ZMod 2) Y) {u w x : Y}
    (hu : u ≠ 0) (hxu : polar q x u = 0) (hxw : polar q x w = 1) :
    LinearIndependent (ZMod 2) ![u, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (polar q x) hst
  rw [polar_add_right, polar_smul_right, polar_smul_right, hxu, hxw, QuadraticMap.polar_zero_right,
    smul_zero, zero_add, smul_eq_mul, mul_one] at h1
  subst h1
  rw [zero_smul, add_zero] at hst
  exact ⟨(smul_eq_zero.1 hst).resolve_right hu, rfl⟩

variable (q : QuadraticForm (ZMod 2) Y)

variable {q}

end CFSG.LinearAlgebra.SteinbergBQ

