module

public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Transvection.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.Transvection.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem transvection_symm_apply {a : V} {l : Module.Dual K V} (hla : l a = 0) (v : V) :
    (LinearEquiv.transvection hla).symm v = v - l v • a := by
  rw [LinearEquiv.symm_apply_eq]
  change v = (v - l v • a) + l (v - l v • a) • a
  rw [map_sub, map_smul, hla]
  simp

end

section

variable {R : Type*} {W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

theorem ofLinearEquiv_transvection_pow_apply {f : Module.Dual R W} {v : W} (h : f v = 0) (m : ℕ)
    (y : W) :
    ((LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.transvection h) ^ m :
      LinearMap.GeneralLinearGroup R W) : W →ₗ[R] W) y = y + ((m : R) * f y) • v := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Units.val_mul, mul_apply_eq_comp, ih]
    change LinearEquiv.transvection h y + ((m : R) * f (LinearEquiv.transvection h y)) • v = _
    rw [LinearEquiv.transvection.apply, map_add, map_smul, h, smul_eq_mul, mul_zero, add_zero]
    push_cast
    module

end

end CFSG

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
variable {R : Type*} {W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

public theorem ofLinearEquiv_transvection_pow_eq_one {f : Module.Dual R W} {v : W} (h : f v = 0) {m : ℕ}
    (hm : (m : R) = 0) :
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.transvection h) ^ m = 1 := by
  apply Units.ext
  apply LinearMap.ext
  intro y
  rw [ofLinearEquiv_transvection_pow_apply, hm, zero_mul, zero_smul, add_zero]
  rfl

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
