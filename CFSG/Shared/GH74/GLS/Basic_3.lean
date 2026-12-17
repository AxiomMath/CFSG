module

public import CFSG.GH74.GLS.Basic
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBAlternatingSymmetric

namespace CFSG.GH74.GLS.C3.Layer1.Bk
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem perfect_of_isPCompIn {H K : Subgroup G} (h : IsPCompIn 2 H K) : ⁅K, K⁆ = K := by
  have hp : Group.IsPerfect (K.subgroupOf H) :=
    CFSG.ComponentClassification.CatalogueBAlternating.pComponent_perfect h.2
  have hp' : Group.IsPerfect K := by
    have e := Subgroup.subgroupOfEquivOfLe h.1
    have := hp
    exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  exact Subgroup.isPerfect_iff.mp hp'

end CFSG.GH74.GLS.C3.Layer1.Bk
