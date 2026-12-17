module

public import CFSG.GH74.GLS.IVK.Statements.Sec4
import CFSG.GroupTheory.LocalCores.Components

namespace CFSG.GH74.GLS.IVK.Lifted
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.IVK
variable {Gs : Type} [Group Gs]

public theorem centralizer_le_normalizer_Ez (z : Gs) :
    centralizer ({z} : Set Gs) ≤ normalizer (IVK.Ez z : Set Gs) := by
  have hn : ((IVK.Ez z).subgroupOf (centralizer ({z} : Set Gs))).Normal := by
    have : (IVK.Ez z).subgroupOf (centralizer ({z} : Set Gs)) = layer ↥(centralizer ({z} : Set Gs)) := by
      unfold IVK.Ez
      exact Subgroup.comap_map_eq_self_of_injective (centralizer ({z} : Set Gs)).subtype_injective
        (layer ↥(centralizer ({z} : Set Gs)))
    rw [this]
    have := CFSG.LocalCores.layer_characteristic (G := ↥(centralizer ({z} : Set Gs)))
    infer_instance
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer (Ez_le_centralizer z)).1 hn

end CFSG.GH74.GLS.IVK.Lifted
