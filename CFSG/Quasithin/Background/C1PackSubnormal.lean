module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.Quasithin.C1Pack

variable {G : Type} [Group G]

theorem isSubnormal_subgroupOf_of_pGroup_quotient [Finite G] {KU Q A : Subgroup G} {p : ℕ} [Fact p.Prime]
    (hQn : (Q.subgroupOf KU).Normal) (hQA : Q ≤ A) (hp : ∀ g ∈ KU, ∃ a : ℕ, g ^ p ^ a ∈ Q) :
    (A.subgroupOf KU).IsSubnormal := by
  have hP : IsPGroup p (↥KU ⧸ Q.subgroupOf KU) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha⟩ := hp g g.2
    refine ⟨a, ?_⟩
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (by simpa using ha))
  have hnil : Group.IsNilpotent (↥KU ⧸ Q.subgroupOf KU) := hP.isNilpotent
  have hsub := isSubnormal_of_isNilpotent
    ((A.subgroupOf KU).map (QuotientGroup.mk' (Q.subgroupOf KU)))
  have h1 := hsub.comap (QuotientGroup.mk' (Q.subgroupOf KU))
  have hker : (QuotientGroup.mk' (Q.subgroupOf KU)).ker ≤ A.subgroupOf KU := by
    rw [QuotientGroup.ker_mk']
    exact fun x hx => hQA hx
  rwa [Subgroup.comap_map_eq_self hker] at h1


end CFSG.Quasithin.C1Pack
