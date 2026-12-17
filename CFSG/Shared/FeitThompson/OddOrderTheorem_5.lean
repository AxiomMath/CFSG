module

public import CFSG.GH74.GLS.Stage2.Local.Defs
import CFSG.FeitThompson.OddOrderTheorem

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L203
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage2.Local
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isSolvable_of_hasNormal2Compl [Finite G] {Y : Subgroup G} (h : HasNormal2Compl Y) :
    Group.IsSolvable ↥Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N, hNY, hNn, hNodd, a, ha⟩ := h
  have h1 : Group.IsSolvable ↥(N.subgroupOf Y) := by
    apply CFSG.FeitThompson.isSolvable_of_odd_natCard _
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNY).toEquiv]
    exact hNodd
  have hp : IsPGroup 2 (↥Y ⧸ N.subgroupOf Y) := by
    rw [IsPGroup.iff_card]
    exact ⟨a, by rw [← Subgroup.index, ha]⟩
  have h2 : Group.IsSolvable (↥Y ⧸ N.subgroupOf Y) := by
    have := hp.isNilpotent
    infer_instance
  exact Group.isSolvable_of_ker_le_range (N.subgroupOf Y).subtype (QuotientGroup.mk' (N.subgroupOf Y))
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

end CFSG.GH74.GLS.Stage2.Final.Thm6.L203
