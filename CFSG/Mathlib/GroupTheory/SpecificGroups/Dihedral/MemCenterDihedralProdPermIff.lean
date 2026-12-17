module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# `CFSG.mem_center_dihedral_prod_perm_iff`

A lemma about notions from `Mathlib.GroupTheory.SpecificGroups.Dihedral`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem mem_center_dihedral_prod_perm_iff (x : DihedralGroup 4 × Equiv.Perm (Fin 5)) :
    x ∈ Subgroup.center (DihedralGroup 4 × Equiv.Perm (Fin 5)) ↔
      x = 1 ∨ x = (DihedralGroup.r 2, 1) := by
  revert x; decide +kernel

end CFSG
