module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.Finite.Trace`

Lemmas about notions from `Mathlib.FieldTheory.Finite.Trace` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] {β : LinearMap.BilinForm (ZMod 2) A}

end

section

open Module
variable {L : Type} [Field L] [Finite L] [Algebra (ZMod 2) L]

theorem eq_zero_of_trace_mul_eq_zero {z : L}
    (h : ∀ w : L, Algebra.trace (ZMod 2) L (z * w) = 0) : z = 0 :=
  (traceForm_nondegenerate (ZMod 2) L).1 z h

end

section

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

theorem eq_zero_of_forall_trace_mul_eq_zero {c : K}
    (h : ∀ y, Algebra.trace (ZMod 2) K (c * y) = 0) : c = 0 := by
  by_contra hc
  obtain ⟨y₀, hy₀⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have := h (y₀ / c)
  rw [mul_div_cancel₀ _ hc, hy₀] at this
  exact one_ne_zero this

theorem exists_eq_trace_mul (f : K →ₗ[ZMod 2] ZMod 2) :
    ∃ δ : K, ∀ y, f y = Algebra.trace (ZMod 2) K (δ * y) := by
  obtain ⟨δ, hδ⟩ :=
    ((Algebra.traceForm (ZMod 2) K).toDual (traceForm_nondegenerate (ZMod 2) K)).surjective f
  refine ⟨δ, fun y => ?_⟩
  have := LinearMap.congr_fun hδ y
  simpa [LinearMap.BilinForm.toDual_def] using this.symm

theorem trace_pow_two_pow [CharP K 2] (x : K) (m : ℕ) :
    Algebra.trace (ZMod 2) K (x ^ 2 ^ m) = Algebra.trace (ZMod 2) K x := by
  let f : K ≃+* K := iterateFrobeniusEquiv K 2 m
  let fA : K ≃ₐ[ZMod 2] K := AlgEquiv.ofCommutes (e := f) (fun y => by
    have hcomp : f.toRingHom.comp (algebraMap (ZMod 2) K) = algebraMap (ZMod 2) K :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun hcomp y)
  have h := Algebra.trace_eq_of_algEquiv fA x
  have hx : fA x = x ^ 2 ^ m := iterateFrobeniusEquiv_def K 2 m x
  rwa [hx] at h

end

end CFSG
