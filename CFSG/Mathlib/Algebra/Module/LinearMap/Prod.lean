module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Data.Nat.Cast.Basic
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.LinearMap.Prod`

Lemmas about notions from `Mathlib.Algebra.Module.LinearMap.Prod` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {F : Type} [Field F] (σ : F ≃+* F)

theorem map_inv_two (σ : F ≃+* F) : σ (2 : F)⁻¹ = (2 : F)⁻¹ := by
  rw [map_inv₀, map_ofNat]

end

section

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {φ : K ≃+* K} {T : V ≃+ V} (hTs : ∀ (a : K) x, T (a • x) = φ a • T x)

include hTs in
theorem semilinear_symm_smul (a : K) (x : V) : T.symm (a • x) = φ.symm a • T.symm x := by
  apply T.injective
  rw [hTs, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end

section

variable {K : Type} [Field K]

theorem units_map_neg_one (σ : K ≃+* K) : Units.map σ.toRingHom.toMonoidHom (-1 : Kˣ) = -1 :=
  Units.ext (by simp)

end

section

theorem cube_eq_one_of_eq {E : Type} [Field E] (σ : E ≃+* E) (hσ : Function.Involutive σ)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x * (σ x)⁻¹ ^ 2 = y * (σ y)⁻¹ ^ 2) : (x / y) ^ 3 = 1 := by
  have hx' : σ x ≠ 0 := (map_ne_zero σ).2 hx
  have hy' : σ y ≠ 0 := (map_ne_zero σ).2 hy
  have h1 : x * σ y ^ 2 = y * σ x ^ 2 := by
    field_simp at h
    linear_combination h
  have h2 : σ x * y ^ 2 = σ y * x ^ 2 := by
    have := congrArg σ h1
    simpa [map_mul, map_pow, hσ x, hσ y] using this
  have h3 : σ x ^ 2 * x * y * (y ^ 3 - x ^ 3) = 0 := by
    linear_combination x * (σ x * y ^ 2 + σ y * x ^ 2) * h2 + x ^ 4 * h1
  have h4 : y ^ 3 - x ^ 3 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx') hx) hy)
    · exact h
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hy)]
  linear_combination -h4

theorem iterate_inv_apply {K : Type*} [Field K] (φ : K ≃+* K) (i : ℕ) (a : K) :
    φ^[i] a⁻¹ = (φ^[i] a)⁻¹ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_inv₀]

end

end CFSG
