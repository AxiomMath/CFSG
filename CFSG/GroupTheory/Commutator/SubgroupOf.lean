module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.GroupTheory

open Subgroup

theorem commutator_zpowers_map_subgroupOf_eq {G H : Type*} [Group G] [Group H]
    {M X : Subgroup G} (f : ↥M →* H) {b : G} (hbM : b ∈ M) (hXM : X ≤ M)
    (h : ⁅Subgroup.zpowers b, X⁆ = X) :
    ⁅Subgroup.zpowers (f ⟨b, hbM⟩), (X.subgroupOf M).map f⁆ = (X.subgroupOf M).map f := by
  have hzp : (Subgroup.zpowers b).subgroupOf M = Subgroup.zpowers (⟨b, hbM⟩ : ↥M) := by
    apply Subgroup.map_injective M.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hbM), MonoidHom.map_zpowers]
    rfl
  rw [← MonoidHom.map_zpowers f ⟨b, hbM⟩, ← Subgroup.map_commutator, ← hzp,
    qd46_commutator_subgroupOf (Subgroup.zpowers_le.mpr hbM) hXM, h]

end CFSG.GroupTheory
