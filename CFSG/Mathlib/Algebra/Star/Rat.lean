module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Star.Rat`

Lemmas about notions from `Mathlib.Algebra.Star.Rat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_or_eq_sq_of_pow' {F : Type} [Field F] {r : ℕ} {φ ψ : F ≃+* F} (hφ : ∀ c, φ c = c ^ r)
    (hψ : (∀ c, ψ c = c ^ r) ∨ ∀ c, ψ c = c ^ (r ^ 2)) : ψ = φ ∨ ψ = φ ^ 2 := by
  rcases hψ with h | h
  · exact Or.inl (RingEquiv.ext fun c => by rw [h, hφ])
  · refine Or.inr (RingEquiv.ext fun c => ?_)
    have h2 : (φ ^ 2) c = φ (φ c) := by rw [pow_two, RingAut.mul_apply]
    rw [h, h2, hφ, hφ, ← pow_mul, pow_two]

theorem exists_ne_of_ne_one {F : Type} [Field F] (σ : F ≃+* F) (hσ1 : σ ≠ 1) :
    ∃ x : F, σ x ≠ x := by
  by_contra h
  push Not at h
  exact hσ1 (RingEquiv.ext fun x => h x)

theorem frob_pow_apply {K : Type*} [Field K] {p : ℕ} {φ : K ≃+* K} (hφ : ∀ c, φ c = c ^ p)
    (n : ℕ) (c : K) : (φ ^ n) c = c ^ p ^ n := by
  induction n with
  | zero => rw [pow_zero, RingAut.one_apply, pow_zero, pow_one]
  | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, hφ, ← pow_mul, ← pow_succ]

theorem ringAut_pow_apply {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) (c : K) :
    (σ ^ n) c = (⇑σ)^[n] c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ]
    exact (ih _).trans rfl

theorem ringAut_pow_apply_of_sq {K : Type*} [Field K] {φ : K ≃+* K} (hφ : ∀ c, φ c = c ^ 2)
    (n : ℕ) (c : K) : (φ ^ n) c = c ^ 2 ^ n := by
  induction n with
  | zero => rw [pow_zero, RingAut.one_apply, pow_zero, pow_one]
  | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, hφ, ← pow_mul, ← pow_succ]

theorem ringEquiv_pow_fix {K : Type*} [Field K] {σ : K ≃+* K} {x : K} (hx : σ x = x) (m : ℕ) : (σ ^ m) x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, RingAut.mul_apply, hx, ih]

theorem sigma_pow_apply {X : Type} [Field X] (σ : X ≃+* X) (q : ℕ) (hq : ∀ c : X, σ c = c ^ q)
    (k : ℕ) (c : X) : (σ ^ k) c = c ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show σ ^ (k + 1) = σ * σ ^ k from pow_succ' σ k]
    show σ ((σ ^ k) c) = c ^ (q ^ (k + 1))
    rw [ih, map_pow, hq, ← pow_mul, pow_succ, mul_comm (q ^ k) q]

section

open Matrix
variable {K : Type} [Field K]

theorem ringEquiv_fix_cube_root {σ : K ≃+* K} (hσ : σ ^ 3 = 1) {ω : K} (hω : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : σ ω = ω := by
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    have : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hω1
    · exact h
  have hσ3 : ∀ x : K, σ (σ (σ x)) = x := fun x => by
    have h := congrArg (fun τ : K ≃+* K => τ x) hσ
    simp only [pow_succ, pow_zero, one_mul, RingAut.mul_apply, RingAut.one_apply] at h
    exact h
  have h1 : (σ ω) ^ 3 = 1 := by rw [← map_pow, hω, map_one]
  have h2 : σ ω ≠ 1 := fun h => hω1 (σ.injective (by rw [h, map_one]))
  have hprod : (σ ω - 1) * (σ ω - ω) * (σ ω - ω ^ 2) = 0 := by
    linear_combination h1 - ((σ ω) ^ 2 - σ ω) * hsum + (σ ω - 1) * hω
  rcases mul_eq_zero.1 hprod with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) h2
    · exact sub_eq_zero.1 h
  · have h3 : σ ω = ω ^ 2 := sub_eq_zero.1 h
    have h4 : σ (σ ω) = ω := by
      rw [h3, map_pow, h3]
      linear_combination ω * hω
    have h5 := hσ3 ω
    rw [h4, h3] at h5
    exfalso
    apply hω1
    have : ω * (ω - 1) = 0 := by linear_combination h5
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hω0
    · exact sub_eq_zero.1 h

end

section

open Matrix
variable {k : Type} [Field k]

theorem ringEquiv_one_apply (t : k) : (1 : k ≃+* k) t = t := rfl

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem ringZpow_apply_eq_self {σ : K ≃+* K} {x : K} (hx : σ x = x) (k : ℤ) : (σ ^ k) x = x := by
  have hx' : σ⁻¹ x = x := by
    rw [RingAut.inv_apply, RingEquiv.symm_apply_eq]
    exact hx.symm
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [_root_.zpow_add_one, RingAut.mul_apply, hx, ih]
  | pred n ih => rw [_root_.zpow_sub_one, RingAut.mul_apply, hx', ih]

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem fixed_pow {σ : K ≃+* K} {x : K} (h : σ x = x) (k : ℕ) : (σ ^ k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ']; exact (congrArg σ ih).trans h

end

section

variable {F : Type*} [Field F]

set_option linter.unusedSectionVars false in
theorem pow_succ_apply (σ : F ≃+* F) (n : ℕ) (x : F) : (σ ^ (n + 1)) x = σ ((σ ^ n) x) := by
  rw [pow_succ']; rfl

end

section

variable {K : Type} [Field K]

theorem ringAut_mul_apply (σ τ : K ≃+* K) (x : K) : (σ * τ) x = σ (τ x) := rfl

theorem uni_fix_cube_root {σ : K ≃+* K} (hσ : σ ^ 3 = 1) {ω : K} (hω : ω ^ 3 = 1) :
    σ ω = ω := by
  by_cases hω1 : ω = 1
  · rw [hω1, map_one]
  have hq : ω ^ 2 + ω + 1 = 0 := by
    have h1 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (sub_eq_zero.1 h) hω1
    · exact h
  have hx : σ ω ^ 2 + σ ω + 1 = 0 := by
    rw [← map_pow, ← map_one σ, ← map_add, ← map_add, hq, map_zero]
  have hσ3 : σ (σ (σ ω)) = ω := by
    have h1 := congrArg (fun τ : K ≃+* K => τ ω) hσ
    simpa only [pow_succ, pow_zero, one_mul, RingAut.mul_apply, RingAut.one_apply] using h1
  have h2 : (σ ω - ω) * (σ ω + ω + 1) = 0 := by linear_combination hx - hq
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h3 : σ ω = ω ^ 2 := by linear_combination h - hq
    have h4 : σ (σ (σ ω)) = ω ^ 2 := by
      rw [h3, map_pow, h3, map_pow, map_pow, h3]
      linear_combination (ω ^ 5 + ω ^ 2) * hω
    rw [hσ3] at h4
    have h5 : ω * (ω - 1) = 0 := by linear_combination -h4
    rcases mul_eq_zero.1 h5 with h | h
    · rw [h] at hω
      norm_num at hω
    · exact hω1 (sub_eq_zero.1 h)

end

section

variable {k : Type} [Field k] [Finite k]

omit [Finite k] in
theorem inv_pow_eq_one {σ : k ≃+* k} {n : ℕ} (hσ : σ ^ n = 1) : σ⁻¹ ^ n = 1 := by
  rw [inv_pow, hσ, inv_one]

end

section

lemma ggJSt3_sigma_sq_one {K : Type} [Field K] (σ : K ≃+* K)
    (hσ2 : ∀ x, σ (σ x) = x) : σ ^ 2 = 1 := by
  ext x
  rw [pow_two]
  exact hσ2 x

theorem ringEquiv_apply_apply_of_sq_eq_one {F : Type} [Field F] (σ : F ≃+* F) (hσ2 : σ ^ 2 = 1)
    (x : F) : σ (σ x) = x := by
  have := congrArg (fun f : F ≃+* F => f x) hσ2
  simpa [pow_two] using this

lemma spUFix_exists_apply_ne_of_ne_one {F : Type*} [Field F] (σ : F ≃+* F) (hσ1 : σ ≠ 1) :
    ∃ x : F, σ x ≠ x := by
  by_contra h
  push Not at h
  exact hσ1 (RingEquiv.ext fun x => h x)

section

open Subgroup Matrix
variable {K : Type} [Field K]

lemma sigma_apply_apply_of_sq_eq_one_twistedE6 {σ : K ≃+* K} (hσ2 : σ ^ 2 = 1) (x : K) :
    σ (σ x) = x := by
  have h := congrArg (fun e : K ≃+* K => e x) hσ2
  simpa [pow_two] using h

end

section

variable {F : Type*} [Field F]

theorem apply_apply_eq_of_mul_self_eq_one {σ : F ≃+* F} (hσσ : σ * σ = 1) (x : F) : σ (σ x) = x := by
  have h := DFunLike.congr_fun hσσ x
  exact h

end

section

variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem twFJ_hom_pow (τ : K ≃+* K) (k : ℕ) (x : K) :
    (τ.toRingHom ^ k) x = (τ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, RingAut.mul_apply]
    exact ih (τ x)

end

section

variable {K : Type} [Field K] {σ : K ≃+* K}

theorem iter_three (σ : K ≃+* K) (c : K) : (σ ^ 3) c = σ (σ (σ c)) :=
  rfl

end

end

end CFSG

end

namespace CFSG.StandardType.ClassicalBlocks

public lemma ggOmW3_orderOf_sigma {K : Type} [Field K] (σ : K ≃+* K)
    (hσ : σ ≠ RingEquiv.refl K) (hσ2 : ∀ x, σ (σ x) = x) : orderOf σ = 2 := by
  exact orderOf_eq_prime (ggJSt3_sigma_sq_one σ hσ2) hσ

end CFSG.StandardType.ClassicalBlocks
