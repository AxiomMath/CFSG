module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Init.Data.Function

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.GeneralLinearGroup.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.GeneralLinearGroup.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {E : Type*} {U : Type*} [Field E] [AddCommGroup U] [Module E U]

theorem gl_apply_inv_apply' (g : LinearMap.GeneralLinearGroup E U) (x : U) :
    (g : Module.End E U) (((g⁻¹ : LinearMap.GeneralLinearGroup E U) : Module.End E U) x) = x := by
  rw [← mul_apply_eq_comp, Units.mul_inv]; rfl

end

section

open Module
variable {F : Type*} {V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem gl_inv_apply_apply (t : LinearMap.GeneralLinearGroup F V) (x : V) :
    ((t⁻¹ : LinearMap.GeneralLinearGroup F V) : V →ₗ[F] V) ((t : V →ₗ[F] V) x) = x := by
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

end

section

open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

end

section

open Module
variable {K : Type*} {W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem conj_sub_one (c x : LinearMap.GeneralLinearGroup K W) :
    ((c * x * c⁻¹ : LinearMap.GeneralLinearGroup K W) : Module.End K W) - 1 =
      (c : Module.End K W) * ((x : Module.End K W) - 1) *
        ((c⁻¹ : LinearMap.GeneralLinearGroup K W) : Module.End K W) := by
  rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]

end

section

open Module Module.End
variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem unit_injective (a : LinearMap.GeneralLinearGroup K V) : Function.Injective (a : End K V) := by
  intro v w h
  have h1 : ∀ x, ((a⁻¹ : LinearMap.GeneralLinearGroup K V) : End K V) ((a : End K V) x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
  rw [← h1 v, ← h1 w, h]

end

section

open scoped commutatorElement
open Module
variable {K : Type*} {M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem gl_mul_apply (a b : LinearMap.GeneralLinearGroup K M) (v : M) :
    ((a * b : LinearMap.GeneralLinearGroup K M) : M →ₗ[K] M) v =
      (a : M →ₗ[K] M) ((b : M →ₗ[K] M) v) := rfl

end

section

theorem injective_unit {K : Type*} [Field K] {W : Type*} [AddCommGroup W]
    [Module K W] (a : LinearMap.GeneralLinearGroup K W) :
    Function.Injective (a : Module.End K W) :=
  a.toLinearEquiv.injective

section

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem gl_ext_card {g h : LinearMap.GeneralLinearGroup K V}
    (H : ∀ x, (g : V →ₗ[K] V) x = (h : V →ₗ[K] V) x) : g = h :=
  Units.ext (LinearMap.ext H)

end

end

end CFSG

end

namespace CFSG.RankThree.PartTwo.Sec17.Ronan1724BFT
open Module
open scoped commutatorElement
variable {K : Type*} {M : Type*} [Field K] [AddCommGroup M] [Module K M]

public theorem gl_injective (a : LinearMap.GeneralLinearGroup K M) :
    Function.Injective (a : M →ₗ[K] M) := by
  intro u v h
  have key : ∀ w : M,
      ((a⁻¹ : LinearMap.GeneralLinearGroup K M) : M →ₗ[K] M) ((a : M →ₗ[K] M) w) = w := fun w => by
    rw [← gl_mul_apply, inv_mul_cancel]
    rfl
  have h' := congrArg ((a⁻¹ : LinearMap.GeneralLinearGroup K M) : M →ₗ[K] M) h
  rwa [key, key] at h'

end CFSG.RankThree.PartTwo.Sec17.Ronan1724BFT
