module

public import CFSG.Quasithin.Background.A3ComponentsCore
public import CFSG.Quasithin.Background.A4Four
import CFSG.Quasithin.Background.A3ComponentsAmbient
import CFSG.Quasithin.Background.F1Models

namespace CFSG.Quasithin.S146zW
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem eq_of_imageOTwoQuot_eq {M L L' : Subgroup G} (hL : L ∈ cComp M) (hL' : L' ∈ cComp M)
    (h : imageOTwoQuot M L = imageOTwoQuot M L') : L = L' := by
  have hinj := map_injOn_cComp_top (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥M))
    (by rw [QuotientGroup.ker_mk']; exact LocalAnalysis.UniquenessCase.UC22.uc22p20d_pCore_solvable M)
  have h2 : L.subgroupOf M = L'.subgroupOf M :=
    hinj (subgroupOf_mem_cComp hL) (subgroupOf_mem_cComp hL') h
  calc L = (L.subgroupOf M).map M.subtype :=
        (Subgroup.map_subgroupOf_eq_of_le (le_of_mem_cComp hL)).symm
    _ = (L'.subgroupOf M).map M.subtype := by rw [h2]
    _ = L' := Subgroup.map_subgroupOf_eq_of_le (le_of_mem_cComp hL')

end CFSG.Quasithin.S146zW
