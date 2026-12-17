module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront07
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Rank13

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.UC22.F07
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem imageModK_opp_eq_pElementSubgroup {p : ℕ} (hp : p.Prime) (H : Subgroup G) :
    ImageModK p H (Opp p H) =
      CFSG.RankThree.PartOne.pElementSubgroup p (⊤ : Subgroup (QuotK7 p H)) := by
  have htop : (⊤ : Subgroup ↥H).map H.subtype = H := by
    ext x
    exact ⟨fun hx => (Subgroup.mem_map.mp hx).elim fun y hy => hy.2 ▸ y.2,
      fun hx => Subgroup.mem_map.mpr ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩⟩
  have hmap : CFSG.RankThree.PartOne.pElementSubgroup p H =
      (CFSG.RankThree.PartOne.pElementSubgroup p (⊤ : Subgroup ↥H)).map H.subtype := by
    rw [CFSG.LocalAnalysis.UniquenessCase.PartTwo.s13_pElementSubgroup_map hp H.subtype ⊤, htop]
  have hsub : (CFSG.RankThree.PartOne.pElementSubgroup p H).subgroupOf H =
      CFSG.RankThree.PartOne.pElementSubgroup p (⊤ : Subgroup ↥H) := by
    rw [hmap, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  unfold ImageModK Opp
  rw [hsub]
  refine (CFSG.LocalAnalysis.UniquenessCase.PartTwo.s13_pElementSubgroup_map hp
    (QuotientGroup.mk' (CFSG.pPrimeCore p ↥H)) ⊤).trans ?_
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
