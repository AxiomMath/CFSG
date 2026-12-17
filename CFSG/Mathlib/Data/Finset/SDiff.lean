module

public import Mathlib.Data.Finset.SDiff

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.SDiff`

Lemmas about notions from `Mathlib.Data.Finset.SDiff` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem symmDiff_singleton_of_notMem {a : ℕ} {U : Finset ℕ} (haU : a ∉ U) :
    symmDiff {a} U = insert a U := by
  ext x
  by_cases hx : x = a <;> simp [hx, haU, symmDiff_def]

end CFSG
