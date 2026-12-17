module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.AlgebraMap`

Lemmas about notions from `Mathlib.Algebra.Polynomial.AlgebraMap` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial in
theorem commute_aeval_right {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {t x : A} (h : Commute t x) (p : R[X]) : Commute t (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n r =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right r t).mul_right (h.pow_right n)

section

open Polynomial Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

end

section

open Polynomial Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem aeval_mem_of_stable {x : Module.End K V} {S : Submodule K V}
    (hS : ∀ s ∈ S, x s ∈ S) (f : K[X]) {s : V} (hs : s ∈ S) : aeval x f s ∈ S := by
  have hpow : ∀ n : ℕ, ((x ^ n) s) ∈ S := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hS _ ih
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem hf hg
  | monomial n c =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact S.smul_mem _ (hpow n)

end

section

open Polynomial Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_mem_of_mapsTo {x : Module.End K V} {U : Submodule K V} (hU : ∀ u ∈ U, x u ∈ U)
    (f : K[X]) {u : V} (hu : u ∈ U) : aeval x f u ∈ U := by
  have hpow : ∀ n : ℕ, (x ^ n) u ∈ U := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hU _ ih
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem hf hg
  | monomial n c =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact U.smul_mem c (hpow n)

end

section

open scoped commutatorElement
open Polynomial Module
variable {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]

end

section

end

end CFSG
