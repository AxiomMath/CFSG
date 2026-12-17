module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Order.CompletePartialOrder

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Submodule.Range`

Lemmas about notions from `Mathlib.Algebra.Module.Submodule.Range` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {ι : Type*} {k : Type*} {M : Type*} [Ring k] [AddCommGroup M] [Module k M]

theorem iSup_range_eq_top_of_sum_eq_one [Fintype ι] {p : ι → Module.End k M}
    (h : ∑ i, p i = 1) : ⨆ i, LinearMap.range (p i) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, p i v := by
    have := congrArg (fun f : Module.End k M => f v) h
    simpa [LinearMap.sum_apply] using this.symm
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨v, rfl⟩

end

end CFSG
