module

public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.LinearCombination

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.BilinearMap`

Lemmas about notions from `Mathlib.LinearAlgebra.BilinearMap` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

theorem exists_pair_eq_one (hBn : ∀ a : V, (∀ x, B x a = 0) → a = 0) {w : V} (hw : w ≠ 0) :
    ∃ x, B x w = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, B x w ≠ 0 := by
    by_contra! h
    exact hw (hBn w h)
  exact ⟨(B x w)⁻¹ • x, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]⟩

end

section

open Module
variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

omit [FiniteDimensional K E] in
theorem B_symm (B : LinearMap.BilinForm K E) (hK2 : (2 : K) = 0) (halt : ∀ e, B e e = 0)
    (a b : E) : B a b = B b a := by
  have h := halt (a + b)
  simp only [map_add, LinearMap.add_apply, halt a, halt b, zero_add, add_zero] at h
  linear_combination h - B b a * hK2

end

section

open Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {A : Module.End K V}

theorem isom_pow (hAB : ∀ v w, B (A v) (A w) = B v w) (i : ℕ) (v w : V) :
    B ((A ^ i) v) ((A ^ i) w) = B v w := by
  induction i generalizing v w with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hAB]

end

end CFSG
