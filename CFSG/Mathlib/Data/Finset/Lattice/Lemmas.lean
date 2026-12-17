module

public import Init.Core
public import Mathlib.Data.Finset.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.Lattice.Lemmas`

Lemmas about notions from `Mathlib.Data.Finset.Lattice.Lemmas` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]
  rfl

end CFSG
