module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Order.CompletePartialOrder

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Semisimple`

Lemmas about notions from `Mathlib.LinearAlgebra.Semisimple` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma eigenspace_iSup_eq_top_over_eigenvalues
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} (hf : f.IsSemisimple) :
    ⨆ μ : f.Eigenvalues, f.eigenspace (μ : ℂ) = ⊤ := by
  calc
    ⨆ μ : f.Eigenvalues, f.eigenspace (μ : ℂ) = ⨆ μ : ℂ, f.eigenspace μ := by
      apply le_antisymm
      · exact iSup_le fun μ => le_iSup (fun ν : ℂ => f.eigenspace ν) μ
      · refine iSup_le fun μ => ?_
        by_cases hμ : f.HasEigenvalue μ
        · exact le_iSup (fun ν : f.Eigenvalues => f.eigenspace (ν : ℂ)) ⟨μ, hμ⟩
        · have hbot : f.eigenspace μ = ⊥ := by
            by_contra hne
            exact hμ hne
          simp [hbot]
    _ = ⊤ := hf.iSup_eigenspace_eq_top

end CFSG
