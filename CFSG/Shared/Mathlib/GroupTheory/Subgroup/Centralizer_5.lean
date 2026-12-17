module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.LocalAnalysis.GLTheoremA.S265
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem subgroupOf_inf_centralizer' {H L D : Subgroup G} (hDH : D ≤ H) :
    (L ⊓ Subgroup.centralizer (D : Set G)).subgroupOf H =
      L.subgroupOf H ⊓ Subgroup.centralizer ((D.subgroupOf H : Subgroup ↥H) : Set ↥H) := by
  rw [burnsideF4d_inf_subgroupOf, centralizer_subgroupOf' hDH]

end CFSG.LocalAnalysis.GLTheoremA.S265
