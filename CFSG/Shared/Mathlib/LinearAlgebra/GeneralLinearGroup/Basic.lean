module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

namespace CFSG
open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

public theorem coe_inv_apply_apply (g : LinearMap.GeneralLinearGroup K V) (v : V) :
    ((g⁻¹ : LinearMap.GeneralLinearGroup K V) : Module.End K V) ((g : Module.End K V) v) = v := by
  rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel]
  rfl

end CFSG

namespace CFSG
open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

public theorem coe_apply_inv_apply (g : LinearMap.GeneralLinearGroup K V) (v : V) :
    (g : Module.End K V) (((g⁻¹ : LinearMap.GeneralLinearGroup K V) : Module.End K V) v) = v := by
  rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel]
  rfl

end CFSG
