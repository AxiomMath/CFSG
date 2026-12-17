module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Algebraic.Defs`

Lemmas about notions from `Mathlib.RingTheory.Algebraic.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem isAlgebraic_of_ringEquiv_algebraMap
    {k K Ω : Type*} [Field k] [Field K] [Field Ω] [Algebra K Ω] [Algebra k Ω]
    (τ : k ≃+* K)
    (halg : ∀ x, algebraMap k Ω x = algebraMap K Ω (τ x))
    (h : Algebra.IsAlgebraic K Ω) : Algebra.IsAlgebraic k Ω := by
  refine Algebra.IsAlgebraic.mk fun ω => ?_
  obtain ⟨p, hp, hp0⟩ := h.isAlgebraic ω
  refine ⟨p.map τ.symm.toRingHom, ?_, ?_⟩
  · rw [Polynomial.map_ne_zero_iff τ.symm.injective]
    exact hp
  · rw [Polynomial.aeval_def] at hp0 ⊢
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap k Ω).comp τ.symm.toRingHom = algebraMap K Ω := by
      ext x
      change (algebraMap k Ω) (τ.symm x) = (algebraMap K Ω) x
      rw [halg (τ.symm x), RingEquiv.apply_symm_apply]
    rw [hcomp]
    exact hp0

end CFSG
