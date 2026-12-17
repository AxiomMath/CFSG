module

public import CFSG.Walter.W67.W1Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.GroupTheory.NoncommCoprod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open Subgroup

theorem s16t3_a6mod_normal_of_sup_of_commute {G : Type*} [Group G] {N K A : Subgroup G}
    (hNA : N ≤ A) (hNK : N ⊔ K = A)
    (hcomm : ∀ n ∈ N, ∀ k ∈ K, n * k = k * n) : (N.subgroupOf A).Normal := by
  rw [Subgroup.normal_subgroupOf_iff hNA]
  intro x a hx ha
  have ha' : a ∈ N ⊔ K := by rw [hNK]; exact ha
  obtain ⟨n, hn, k, hk, rfl⟩ := CFSG.mem_sup_of_comm hcomm ha'
  have hkx : k * x * k⁻¹ = x := by
    rw [← hcomm x hx k hk, mul_assoc, mul_inv_cancel, mul_one]
  have hconj : (n * k) * x * (n * k)⁻¹ = n * x * n⁻¹ := by
    rw [mul_inv_rev]
    calc n * k * x * (k⁻¹ * n⁻¹) = n * (k * x * k⁻¹) * n⁻¹ := by group
      _ = n * x * n⁻¹ := by rw [hkx]
  rw [hconj]
  exact N.mul_mem (N.mul_mem hn hx) (N.inv_mem hn)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
