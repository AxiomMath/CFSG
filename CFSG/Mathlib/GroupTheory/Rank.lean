module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Rank`

Lemmas about notions from `Mathlib.GroupTheory.Rank` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem isCyclic_of_rank_le_one {A : Type*} [Group A] [Finite A] (h : Group.rank A ≤ 1) :
    IsCyclic A := by
  obtain ⟨s, hs, hcl⟩ := Group.rank_spec A
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp (hs ▸ h : s.card ≤ 1)
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨x, top_unique ?_⟩
  rw [← hcl, Subgroup.zpowers_eq_closure]
  refine Subgroup.closure_mono fun y hy => ?_
  have := hx hy
  simpa using this

theorem rank_le_one_of_isCyclic {G : Type} [Group G] [Finite G] (h : IsCyclic G) :
    Group.rank G ≤ 1 := by
  obtain ⟨g, hg⟩ := h.exists_generator
  have hcl : Subgroup.closure (({g} : Finset G) : Set G) = ⊤ := by
    rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]
    exact (Subgroup.eq_top_iff' _).mpr hg
  simpa using Group.rank_le hcl

end CFSG
