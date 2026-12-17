module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# Supplementary lemmas for `Mathlib.Analysis.InnerProductSpace.Spectrum`

Lemmas about notions from `Mathlib.Analysis.InnerProductSpace.Spectrum` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma trace_restrict_pow_eigenspace_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} (μ : f.Eigenvalues) (k : ℕ) :
    LinearMap.trace ℂ (f.eigenspace (μ : ℂ))
      ((f ^ k).restrict
        (Module.End.pow_apply_mem_of_forall_mem k
          (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp
            (Module.End.eigenspace_mem_invtSubmodule f (μ : ℂ))))) =
      (μ : ℂ) ^ k * Module.finrank ℂ (f.eigenspace (μ : ℂ)) := by
  let hμ :
      ∀ x : V, x ∈ f.eigenspace (μ : ℂ) → f x ∈ f.eigenspace (μ : ℂ) :=
    f.mem_invtSubmodule_iff_forall_mem_of_mem.mp
      (Module.End.eigenspace_mem_invtSubmodule f (μ : ℂ))
  have hrestrict :
      ((f ^ k).restrict (Module.End.pow_apply_mem_of_forall_mem k hμ)) =
        ((μ : ℂ) ^ k • LinearMap.id : Module.End ℂ (f.eigenspace (μ : ℂ))) := by
    calc
      ((f ^ k).restrict (Module.End.pow_apply_mem_of_forall_mem k hμ)) = (f.restrict hμ) ^ k := by
        symm
        exact Module.End.pow_restrict k hμ
      _ = (((μ : ℂ) • LinearMap.id : Module.End ℂ (f.eigenspace (μ : ℂ))) ^ k) := by
        rw [Module.End.restrict_eigenspace]
      _ = ((μ : ℂ) ^ k • (LinearMap.id : Module.End ℂ (f.eigenspace (μ : ℂ)))) := by
        simpa using smul_pow (μ : ℂ) (LinearMap.id : Module.End ℂ (f.eigenspace (μ : ℂ))) k
      _ = (μ : ℂ) ^ k • LinearMap.id := by
        simp
  rw [hrestrict]
  simp [LinearMap.trace_id, smul_eq_mul]

end CFSG
