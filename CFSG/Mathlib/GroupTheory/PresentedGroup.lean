module

public import Init.Core
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.PresentedGroup`

Lemmas about notions from `Mathlib.GroupTheory.PresentedGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finite_congr {ι : Type*} {S T : Set (FreeGroup ι)} (h : S = T)
    [Finite (PresentedGroup S)] : Finite (PresentedGroup T) := by
  subst h; infer_instance

section

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal]

set_option linter.unusedSectionVars false in
theorem quotCent_mem_of_map_mem_of_le {T : Subgroup G} (hNT : N ≤ T) {x : G}
    (hx : QuotientGroup.mk' N x ∈ T.map (QuotientGroup.mk' N)) : x ∈ T := by
  have h2 := (Subgroup.mem_comap).mpr hx
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNT] at h2

end

end CFSG
