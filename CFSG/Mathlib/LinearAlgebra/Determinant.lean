module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Determinant`

Lemmas about notions from `Mathlib.LinearAlgebra.Determinant` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma det_smulOfUnit {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (u : Kˣ) :
    LinearEquiv.det (LinearEquiv.smulOfUnit u : V ≃ₗ[K] V) = u ^ Module.finrank K V := by
  apply Units.ext
  rw [LinearEquiv.coe_det, Units.val_pow_eq_pow_val]
  have h : ((LinearEquiv.smulOfUnit u : V ≃ₗ[K] V) : V →ₗ[K] V) =
      (u : K) • (1 : V →ₗ[K] V) := by
    ext x
    rfl
  rw [h, LinearMap.det_smul, map_one, mul_one]

theorem gl65_sq_eq_one_of_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : Module.finrank K V = 2) (c : V ≃ₗ[K] V) (hdet : LinearEquiv.det c = 1) (r : K)
    (hr : (c : V →ₗ[K] V) = r • (1 : V →ₗ[K] V)) : c ^ 2 = 1 := by
  have h1 : r ^ 2 = 1 := by
    have h := congrArg Units.val hdet
    rw [LinearEquiv.coe_det, hr, LinearMap.det_smul, hV, map_one, mul_one] at h
    simpa using h
  have hc : ∀ x, c x = r • x := fun x => by simpa using LinearMap.congr_fun hr x
  ext x
  rw [pow_two, mul_apply_eq_comp, hc, hc, ← mul_smul, ← pow_two, h1, one_smul]
  rfl

end CFSG
