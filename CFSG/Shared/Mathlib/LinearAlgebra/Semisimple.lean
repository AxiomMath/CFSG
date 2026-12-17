module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleRing.Principal
import CFSG.Mathlib.Analysis.InnerProductSpace.Semisimple
import CFSG.Mathlib.Analysis.InnerProductSpace.Spectrum
import CFSG.Mathlib.LinearAlgebra.Semisimple
import Mathlib.Algebra.DirectSum.LinearMap

namespace CFSG.Theory.Representation

public lemma trace_pow_eq_sum_eigenvalues
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} {n k : ℕ}
    (hn : n ≠ 0) (hpow : f ^ n = 1) :
    LinearMap.trace ℂ V (f ^ k) =
      ∑ μ : f.Eigenvalues, ((μ : ℂ) ^ k * Module.finrank ℂ (f.eigenspace (μ : ℂ))) := by
  classical
  let N : f.Eigenvalues → Submodule ℂ V := fun μ => f.eigenspace (μ : ℂ)
  have hsemi : f.IsSemisimple := end_isSemisimple_of_pow_eq_one f hn hpow
  have hindep : iSupIndep N := by
    change iSupIndep (f.eigenspace ∘ (fun μ : f.Eigenvalues => (μ : ℂ)))
    exact f.eigenspaces_iSupIndep.comp Subtype.coe_injective
  have htop : iSup N = ⊤ := by
    simpa [N] using eigenspace_iSup_eq_top_over_eigenvalues (f := f) hsemi
  have hds : DirectSum.IsInternal N :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop
  have hmap : ∀ μ : f.Eigenvalues, Set.MapsTo (f ^ k) (N μ) (N μ) := by
    intro μ
    exact Module.End.pow_apply_mem_of_forall_mem k
      (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (Module.End.eigenspace_mem_invtSubmodule f (μ : ℂ)))
  calc
    LinearMap.trace ℂ V (f ^ k) =
      ∑ μ : f.Eigenvalues, LinearMap.trace ℂ (N μ) ((f ^ k).restrict (hmap μ)) := by
        simpa [N] using LinearMap.trace_eq_sum_trace_restrict hds hmap
    _ = ∑ μ : f.Eigenvalues, ((μ : ℂ) ^ k * Module.finrank ℂ (f.eigenspace (μ : ℂ))) := by
      refine Finset.sum_congr rfl ?_
      intro μ hμ
      simpa [N] using trace_restrict_pow_eigenspace_eq (f := f) μ k

end CFSG.Theory.Representation
