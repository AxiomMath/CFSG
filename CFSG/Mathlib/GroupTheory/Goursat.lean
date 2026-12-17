module

public import Init.Core
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Goursat`

Lemmas about notions from `Mathlib.GroupTheory.Goursat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem map_map_conj_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup G)
    (g : G) : (H.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' N) =
      (H.map (QuotientGroup.mk' N)).map (MulAut.conj (QuotientGroup.mk' N g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG
