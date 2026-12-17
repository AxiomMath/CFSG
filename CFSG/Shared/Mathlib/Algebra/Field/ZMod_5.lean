module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import CFSG.Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType.GGQ2Frame.PlaneRaw

public theorem pcg_sq_pow {x : ZMod 3} (hx : x ≠ 0) : x ^ 2 = 1 := by
  rw [pow_two]; exact sign_sq hx

end CFSG.StandardType.GGQ2Frame.PlaneRaw

namespace CFSG.GF2Type.Smith1979.Case2.Sp
open Module
variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

omit [FiniteDimensional (ZMod 2) W] in
public theorem alt_symm (α : LinearMap.BilinForm (ZMod 2) W) (hα : ∀ u, α u u = 0) (u v : W) :
    α u v = α v u := by
  have h := hα (u + v)
  simp only [map_add, LinearMap.add_apply, hα u, hα v, zero_add, add_zero] at h
  exact (CFSG.zmod2_eq_of_add_eq_zero h).symm

end CFSG.GF2Type.Smith1979.Case2.Sp

namespace CFSG.LargeExtraspecial.OrthoF2
open Module
open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem map_smul_zmod2 (q : QuadraticForm (ZMod 2) V) (c : ZMod 2) (x : V) :
    q (c • x) = c * q x := by
  rw [QuadraticMap.map_smul, smul_eq_mul, zmod2_mul_self]

end CFSG.LargeExtraspecial.OrthoF2
