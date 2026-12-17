module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Order.Lemmas
public import Init.SimpLemmas
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coprod.Basic`

Lemmas about notions from `Mathlib.GroupTheory.Coprod.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_finset_closure_eq_of_isCyclic {G : Type*} [Group G] (H : Subgroup G)
    [IsCyclic H] : ∃ s : Finset G, s.card ≤ 1 ∧ Subgroup.closure (s : Set G) = H := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨{(g : G)}, by simp, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le, Finset.coe_singleton, Set.singleton_subset_iff]
    exact g.2
  · intro h hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨h, hh⟩)
    rw [Finset.coe_singleton]
    have : (h : G) = (g : G) ^ k := by rw [← Subgroup.coe_zpow, hk]
    rw [this]
    exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton _)) k

end CFSG
