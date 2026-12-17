module

public import CFSG.Dihedral.BlueprintDefs
public import CFSG.RankThree.PartOne.S9.Defs
import CFSG.Dihedral.OriginalSylowControl

namespace CFSG.RankThree.PartOne.Extract
open Subgroup
open CFSG
open CFSG.DihedralBlueprint
variable {H : Type} [Group H] [Finite H]

public theorem isSylowOf_of_isSylowIn {q : ℕ} [Fact q.Prime] {Q F : Subgroup H} (h : IsSylowIn q Q F) :
    IsSylowOf q Q F := by
  obtain ⟨Q', hQ'⟩ := (isSylowIn_iff_exists_sylow q Q F).mp h
  refine ⟨h.1, h.2.1, ?_⟩
  have hsub : Q.subgroupOf F = (Q' : Subgroup F) := by
    rw [← hQ']
    exact comap_map_eq_self_of_injective F.subtype_injective _
  have : Q.relIndex F = (Q' : Subgroup F).index := by
    rw [Subgroup.relIndex, hsub]
  rw [this]
  exact Sylow.not_dvd_index Q'

end CFSG.RankThree.PartOne.Extract
