module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.Atoms

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {X : Type} [Group X] [Finite X]

theorem exists_coatom_ge {M : Subgroup X} (hM : M ≠ ⊤) : ∃ C : Subgroup X, IsCoatom C ∧ M ≤ C :=
  (IsCoatomic.eq_top_or_exists_le_coatom M).resolve_left hM

end

end CFSG
