module

public import Init.Core
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar

/-!
# Supplementary lemmas for `Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset`

Lemmas about notions from `Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Pointwise in
theorem smul_finset_eq_map_perm {α : Type*} [DecidableEq α]
    (g : Equiv.Perm α) (s : Finset α) : g • s = s.map g.toEmbedding := by
  rw [Finset.smul_finset_def, Finset.map_eq_image]
  rfl

end CFSG
