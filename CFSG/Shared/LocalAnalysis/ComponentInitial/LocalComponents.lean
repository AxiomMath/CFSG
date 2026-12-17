module

public import CFSG.Assembly.Defs
import CFSG.GroupTheory.LocalCores.Layer.CentralExtension
import CFSG.LocalAnalysis.ComponentInitial.LocalComponents

namespace CFSG.LocalAnalysis.SymplecticFourStandard
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial

public theorem isComponentOf_map_subtype {G : Type*} [Group G] {H : Subgroup G} (S : Subgroup H)
    (hSn : S.Normal) (hSs : IsSimpleGroup S) (hSnab : ∃ a b : S, a * b ≠ b * a) :
    CFSG.Assembly.IsComponentOf (S.map H.subtype) H := by
  rw [isComponentOf_iff_isComponent_subgroupOf (map_subtype_le S)]
  have hS : (S.map H.subtype).subgroupOf H = S :=
    comap_map_eq_self_of_injective H.subtype_injective S
  rw [hS]
  exact ⟨(CFSG.LocalCores.isQuasisimple_of_isSimpleGroup hSnab).1, hSn.isSubnormal⟩

end CFSG.LocalAnalysis.SymplecticFourStandard
