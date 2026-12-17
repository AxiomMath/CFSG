module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.ULift`

Lemmas about notions from `Mathlib.Algebra.Field.ULift` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ringHom_pow_comm {K : Type} [Field K] {σ : K →+* K} {δ : K ≃+* K}
    (hδ : ∀ c, δ (σ c) = σ (δ c)) (n : ℕ) (c : K) : δ ((σ ^ n) c) = (σ ^ n) (δ c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, Function.comp_apply, ih, hδ]

theorem sq_eq_one_fixed {L : Type} [Field L] (σ : L ≃+* L) {ε : L}
    (h : ε * ε = 1) : σ ε = ε := by
  have : (ε - 1) * (ε + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [sub_eq_zero.1 h1, map_one]
  · rw [eq_neg_of_add_eq_zero_left h1, map_neg, map_one]

section

variable {L : Type} [Field L] {σ : L →+* L}

theorem symm_comm_of_comm {τ : L ≃+* L} (hτ : ∀ c, τ (σ c) = σ (τ c)) (c : L) :
    τ.symm (σ c) = σ (τ.symm c) := by
  rw [RingEquiv.symm_apply_eq, hτ, RingEquiv.apply_symm_apply]

end

section

lemma psuC3bg3b_pair_lhs_inv {E E' : Type} [Field E] [Field E'] (ι0 : E ≃+* E')
    {x : E'} {y : E} (h1 : ι0 y * x = 1) : ι0.symm x * y = 1 := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have h : ι0 y = x⁻¹ := eq_inv_of_mul_eq_one_left h1
  have hy : y = ι0.symm (x⁻¹) := by
    rw [← h, RingEquiv.symm_apply_apply]
  have hx' : ι0.symm x ≠ 0 := fun h0 =>
    hx (by rw [← RingEquiv.apply_symm_apply ι0 x, h0, map_zero])
  rw [hy, map_inv₀]
  exact mul_inv_cancel₀ hx'

section

open Matrix
variable {F : Type} [Field F] [Finite F] [CharP F 2] (σ : F ≃+* F)

omit [Finite F] [CharP F 2] in
theorem u4l_sigma_ne_zero {x : F} (hx : x ≠ 0) : σ x ≠ 0 := by
  intro h
  apply hx
  apply σ.injective
  rw [h, map_zero]

end

section

open Matrix
variable {K : Type} [Field K]

theorem eq_or_eq_sq_of_ringEquiv {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) (σ : K ≃+* K) :
    σ τ = τ ∨ σ τ = τ ^ 2 := by
  have hs : τ ^ 2 + τ + 1 = 0 := by
    have hne : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ1
    have : (τ - 1) * (τ ^ 2 + τ + 1) = 0 := by linear_combination hτ
    exact (mul_eq_zero.mp this).resolve_left hne
  have hσs : σ τ ^ 2 + σ τ + 1 = 0 := by
    have := congrArg σ hs
    simpa using this
  have key : (σ τ - τ) * (σ τ - τ ^ 2) = 0 := by linear_combination hσs - (σ τ) * hs + hτ
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end

section

open scoped commutatorElement
variable {F : Type} [Field F] [CharP F 2] {σ : F ≃+* F}

omit [CharP F 2] in
theorem h89_ne_zero {μ : F} (hμ : σ μ * μ = 1) : μ ≠ 0 := by
  rintro rfl
  simp at hμ

end

section

variable {K : Type} [Field K] [Finite K] {σ : K ≃+* K}

omit [Finite K] in
theorem alp_decomp {σ : K ≃+* K} (hσ2 : ∀ x : K, σ (σ x) = x) {u : K} (hu : σ u ≠ u) (c : K) :
    ∃ a b : K, σ a = a ∧ σ b = b ∧ c = a + b * u := by
  have hu' : u - σ u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  obtain ⟨b, hb⟩ : ∃ b : K, b = (c - σ c) * (u - σ u)⁻¹ := ⟨_, rfl⟩
  have hbu : b * (u - σ u) = c - σ c := by
    rw [hb]
    exact inv_mul_cancel_right₀ hu' (c - σ c)
  have hσb : σ b = b := by
    rw [hb, map_mul, map_sub, map_inv₀, map_sub, hσ2 c, hσ2 u,
      show σ c - c = -(c - σ c) by ring, show σ u - u = -(u - σ u) by ring, inv_neg]
    ring
  refine ⟨c - b * u, b, ?_, hσb, by ring⟩
  rw [map_sub, map_mul, hσb]
  linear_combination hbu

end

end

end CFSG
