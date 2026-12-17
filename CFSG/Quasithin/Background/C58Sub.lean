module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.Quasithin.C58

open Subgroup

variable {G : Type*} [Group G]

theorem isSubnormal_subgroupOf_of_pow_mem [Finite G] {p : ℕ} [Fact p.Prime]
    {N A B : Subgroup G} (hNA : N ≤ A) (hAB : A ≤ B) (hBN : B ≤ normalizer (N : Set G))
    (hp : ∀ b ∈ B, ∃ k : ℕ, b ^ p ^ k ∈ N) : (A.subgroupOf B).IsSubnormal := by
  set N' : Subgroup B := N.subgroupOf B with hN'
  have hN'n : N'.Normal := (normal_subgroupOf_iff_le_normalizer (hNA.trans hAB)).mpr hBN
  have hp' : IsPGroup p (↥B ⧸ N') := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H b =>
      obtain ⟨k, hk⟩ := hp b b.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hk
  have : Group.IsNilpotent (↥B ⧸ N') := hp'.isNilpotent
  have h1 := (isSubnormal_of_isNilpotent ((A.subgroupOf B).map (QuotientGroup.mk' N'))).comap
    (QuotientGroup.mk' N')
  rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr
    (fun x hx => (mem_subgroupOf.mpr (hNA (mem_subgroupOf.mp hx))))] at h1

end CFSG.Quasithin.C58
