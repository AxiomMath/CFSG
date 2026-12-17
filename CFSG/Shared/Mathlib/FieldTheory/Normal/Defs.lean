module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Defs.Basic

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem zpowers_cases {x : G} (h : x * x = 1) {s : G} (hs : s ∈ Subgroup.zpowers x) :
    s = 1 ∨ s = x := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
  have hsq : x ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact h
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left; rw [zpow_mul, hsq, one_zpow]
  · right; rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem subgroupOf_subtype_map (A : Subgroup Y) (X : Subgroup ↥A) :
    (X.map A.subtype).subgroupOf A = X :=
  comap_map_eq_self_of_injective A.subtype_injective X

end CFSG
