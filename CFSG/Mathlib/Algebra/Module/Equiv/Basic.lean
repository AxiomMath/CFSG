module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.LinearCombination

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Equiv.Basic`

Lemmas about notions from `Mathlib.Algebra.Module.Equiv.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem pow_apply_of_eq_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} {x : V} {μ : K} (hx : f x = μ • x) (n : ℕ) :
    (f ^ n) x = μ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]

section

open Module
variable {L : Type*} [Field L] [CharP L 2] {V : Type*} [AddCommGroup V] [Module L V] {c : Module.End L V}

omit [CharP L 2] in
theorem pow_apply_of_eigen' {x : V} {μ : L} (hμ : c x = μ • x) (k : ℕ) : (c ^ k) x = μ ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hμ, smul_smul, pow_succ]

end

section

variable {E : Type*} {W : Type*} [Field E] [AddCommGroup W] [Module E W]

theorem pow_apply_of_eigen {T : Module.End E W} {c : E} {v : W} (hv : T v = c • v) (n : ℕ) :
    (T ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ']

end

section

universe u v

open Polynomial in
theorem k328dpuo_test_poly {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) (hω3 : ω ^ 3 = 1)
    (hT3 : T ^ 3 = 1) :
    (T - 1) * (T - ω • 1) * (T - ω ^ 2 • 1) = 0 := by
  have h1 : (1 : K) + ω + ω ^ 2 = 0 := by linear_combination hω
  have hfac : (Polynomial.X - Polynomial.C (1 : K)) * (Polynomial.X - Polynomial.C ω) *
      (Polynomial.X - Polynomial.C (ω ^ 2)) = Polynomial.X ^ 3 - Polynomial.C (1 : K) := by
    rw [map_one]
    ring_nf
    have hA : (1 : K[X]) + Polynomial.C ω + Polynomial.C (ω ^ 2) = 0 := by
      simpa [map_add, map_one] using congrArg (Polynomial.C : K →+* K[X]) h1
    have hB : Polynomial.C ω * Polynomial.C (ω ^ 2) = 1 := by
      have h2 : ω * ω ^ 2 = 1 := by linear_combination hω3
      simpa [map_mul, map_one] using congrArg (Polynomial.C : K →+* K[X]) h2
    linear_combination (Polynomial.X - Polynomial.X ^ 2) * hA + (Polynomial.X - 1) * hB
  let aevalT : K[X] →ₐ[K] Module.End K V :=
    @Polynomial.aeval K (Module.End K V) _ _ (Module.End.instAlgebra K K V) T
  have h := congrArg aevalT hfac
  simpa only [aevalT, Polynomial.aeval_X, Polynomial.aeval_C, map_neg, map_add, map_sub, map_mul,
    map_pow, map_one, ← Algebra.algebraMap_eq_smul_one, hT3, sub_eq_add_neg, add_neg_cancel] using h

theorem p9uOCnt_trans_conj_mul {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W)
    (f g : W ≃ₗ[K] W) :
    e.trans ((f * g).trans e.symm) =
      (e.trans (f.trans e.symm)) * (e.trans (g.trans e.symm)) := by
  ext x
  simp only [LinearEquiv.trans_apply, mul_apply_eq_comp, LinearEquiv.apply_symm_apply]

lemma smulOfUnit_comm {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (μ : kˣ) (y : V ≃ₗ[k] V) :
    LinearEquiv.smulOfUnit μ * y = y * LinearEquiv.smulOfUnit μ := by
  apply LinearEquiv.ext
  intro v
  change (μ : k) • y v = y ((μ : k) • v)
  rw [map_smul]

section

open Module
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

end

section

open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem cube_apply {g : Module.End K V} (hg3 : g ^ 3 = 1) (x : V) : g (g (g x)) = x := by
  have := congrArg (fun f : Module.End K V => f x) hg3
  simpa [pow_succ] using this

end

section

open scoped IsMulCommutative
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem coe_pow_end (c : W ≃ₗ[K] W) (n : ℕ) :
    ((c ^ n : W ≃ₗ[K] W) : Module.End K W) = (c : Module.End K W) ^ n :=
  map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := K) (M := W)) c n

end

section

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {H : Type*} [Group H] (ρ : H →* Module.End K V)

theorem rep_apply_rep_inv (g : H) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

end

end

end CFSG
