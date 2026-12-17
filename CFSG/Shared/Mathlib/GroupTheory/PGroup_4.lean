module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.LocalAnalysis.EvenBN.GMSK.OddSymplectic
open Subgroup
variable {G : Type*} [Group G]

public theorem exists_isPGroup_two_le_of_commute [Finite G] {H : Subgroup G} {a b : G} (haH : a ∈ H)
    (hbH : b ∈ H) (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) (ha1 : a ≠ 1)
    (hb1 : b ≠ 1) (hne : a ≠ b) :
    ∃ Q : Subgroup G, Q ≤ H ∧ IsPGroup 2 Q ∧ 3 ≤ Nat.card Q := by
  refine ⟨zpowers a ⊔ zpowers b, sup_le ((zpowers_le).mpr haH) ((zpowers_le).mpr hbH),
    IsPGroup.to_sup_of_normal_right' (isPGroup_two_zpowers_of_mul_self ha)
      (isPGroup_two_zpowers_of_mul_self hb) ?_,
    three_le_card_of_mem (Subgroup.mem_sup_left (mem_zpowers a)) (Subgroup.mem_sup_right (mem_zpowers b)) ha1 hb1 hne⟩
  rw [zpowers_le, mem_normalizer_iff]
  have hc : ∀ k : ℤ, a * b ^ k * a⁻¹ = b ^ k := fun k => by
    rw [(Commute.zpow_right hab k).eq, mul_inv_cancel_right]
  intro x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (hc k).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : a * x * a⁻¹ = a * b ^ k * a⁻¹ := by rw [hc k]; exact hk.symm
    simpa using h1.symm

end CFSG.LocalAnalysis.EvenBN.GMSK.OddSymplectic
