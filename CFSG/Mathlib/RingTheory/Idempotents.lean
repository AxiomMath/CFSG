module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Idempotents

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Idempotents`

Lemmas about notions from `Mathlib.RingTheory.Idempotents` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {ι : Type*} {k : Type*} {M : Type*} [Ring k] [AddCommGroup M] [Module k M]

theorem iSupIndep_range_of_orthogonalIdempotents {p : ι → Module.End k M}
    (hp : OrthogonalIdempotents p) : iSupIndep fun i => LinearMap.range (p i) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (p j)) ≤ LinearMap.ker (p i) := by
    refine iSup₂_le fun j hj => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, hp.ortho (Ne.symm hj)]
    rfl
  have h0 : p i x = 0 := hle hx'
  obtain ⟨y, rfl⟩ := hx
  have hidem : p i (p i y) = p i y := by
    rw [← mul_apply_eq_comp, (hp.idem i).eq]
  calc p i y = p i (p i y) := hidem.symm
    _ = 0 := h0

end

end CFSG
