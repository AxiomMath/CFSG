module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct

namespace CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoTwelve
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_inf_centralizer {N : Subgroup G} {g : G}
    (hg : g ∈ normalizer (N : Set G)) :
    g ∈ normalizer ((N ⊓ centralizer (N : Set G) : Subgroup G) : Set G) :=
  mem_normalizer_inf_of_mem hg (mem_normalizer_centralizer_of hg)

end CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoTwelve
