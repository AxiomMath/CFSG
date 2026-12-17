module

public import CFSG.ClassicalInvolution.WeakCT.Defs
import CFSG.ClassicalInvolution.WeakCT.Standard
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.GH74.L5U5
open CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups
variable {K : Type} [Field K] {G : Type} [Group G]

public theorem linearBlockStandardPair_subgroupOf {W U V : Subgroup G}
    (h : LinearBlockStandardPair K W U V) (N : Subgroup G) (hU : U ≤ N) (hV : V ≤ N) :
    LinearBlockStandardPair K (W.subgroupOf N) (U.subgroupOf N) (V.subgroupOf N) := by
  have hW : W ≤ N := (ClassicalInvolution.Asc77.T7Z.linearBlockStandardPair_range_eq_sup h) ▸ sup_le hU hV
  obtain ⟨θ, c, hrange, hker, hor⟩ := h
  have hN : ∀ g, θ g ∈ N := fun g => hW (hrange ▸ ⟨g, rfl⟩)
  refine ⟨θ.codRestrict N hN, c, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_eq_map, map_codRestrict_eq, ← MonoidHom.range_eq_map, hrange]
  · rw [MonoidHom.ker_codRestrict]
    exact hker
  · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [map_codRestrict_eq, map_codRestrict_eq, h1, h2]
      exact ⟨rfl, rfl⟩
    · right
      rw [map_codRestrict_eq, map_codRestrict_eq, h1, h2]
      exact ⟨rfl, rfl⟩

end CFSG.GH74.L5U5
