module

public import Mathlib.GroupTheory.PGroup
import CFSG.Foundations.KCore
import Mathlib.GroupTheory.Nilpotent

namespace CFSG.Quasithin.A10
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem exists_mem_inf_normalizer_not_mem [Finite G] {U V : Subgroup G} (hV : IsPGroup 2 V)
    (hUV : U ≤ V) (hne : U ≠ V) :
    ∃ x ∈ V ⊓ Subgroup.normalizer (U : Set G), x ∉ U := by
  have : Group.IsNilpotent V := hV.isNilpotent
  have hlt : U.subgroupOf V < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hne ?_
    refine le_antisymm hUV ?_
    intro v hv
    have : (⟨v, hv⟩ : V) ∈ U.subgroupOf V := htop ▸ Subgroup.mem_top _
    exact this
  have hnorm := Group.normalizerCondition_of_isNilpotent (G := V) _ hlt
  obtain ⟨x, hx, hxn⟩ := Set.exists_of_ssubset hnorm
  refine ⟨x, ?_, hxn⟩
  rw [← QuasithinUnique.map_subtype_normalizer hUV]
  exact ⟨x, hx, rfl⟩

end CFSG.Quasithin.A10
