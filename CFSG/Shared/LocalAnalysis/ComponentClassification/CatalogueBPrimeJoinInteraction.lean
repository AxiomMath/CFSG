module

public import CFSG.GH74.GLS.Basic
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBPrimeJoinInteraction

namespace CFSG.GH74.GLS.C3.Layer1.PumpH1
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

public theorem eq_of_isPCompIn_self {K K' : Subgroup G} (hK : IsPCompIn 2 K K) (hK' : IsPCompIn 2 K K') :
    K' = K := by
  have h := (CFSG.ComponentClassification.CatalogueBPrimeJoin.distinct_p_components_core_commutation
    2 Nat.prime_two (K'.subgroupOf K) (K.subgroupOf K) hK'.2 hK.2).1
    (fun a _ => Subgroup.mem_subgroupOf.2 a.2)
  have h4 := Subgroup.subgroupOf_inj.mp h
  rwa [inf_eq_left.mpr hK'.1, inf_eq_left.mpr hK.1] at h4

end CFSG.GH74.GLS.C3.Layer1.PumpH1
