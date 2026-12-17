module

public import CFSG.Walter.Bender1970.S2.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Bender1970_19
import CFSG.GroupTheory.Fitting.MulEquiv
import CFSG.Adapters.GeneralizedFittingTop

public section

namespace CFSG.Walter

open CFSG.GorensteinWalter

universe u

theorem generalizedFittingSubgroupOf_subgroupOf_eq_self {G : Type u} [Group G] [Finite G]
    {H C : Subgroup G} (hCH : C ≤ H) (hC : generalizedFittingSubgroupOf C = C) :
    generalizedFittingSubgroupOf (C.subgroupOf H) = C.subgroupOf H := by
  have hmap : (C.subgroupOf H).map H.subtype = C := by
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hCH]
  apply Subgroup.map_injective H.subtype_injective
  rw [GorensteinWalter.generalizedFittingSubgroupOf_map_subtype, hmap, hC]

end CFSG.Walter
