module

public import Mathlib.GroupTheory.Index

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B

open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem ncard_mul_set_mul_card_inf (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K := by
  have h1 := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient K (H : Set G)
  have himg : Nat.card ↥((H : Set G).image ((↑) : G → G ⧸ K)) = K.relIndex H := by
    have horb : MulAction.orbit ↥H ((1 : G) : G ⧸ K) = (H : Set G).image ((↑) : G → G ⧸ K) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨(a : G), a.2, by simp [Subgroup.smul_def]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, by simp [Subgroup.smul_def]⟩
    have hstab : MulAction.stabilizer ↥H ((1 : G) : G ⧸ K) = K.subgroupOf H := by
      ext a
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
      have : (a • ((1 : G) : G ⧸ K)) = ((a : G) : G ⧸ K) := by
        simp [Subgroup.smul_def]
      rw [this, QuotientGroup.eq]
      constructor
      · intro h
        simpa using K.inv_mem h
      · intro h
        simpa using K.inv_mem h
    have := MulAction.index_stabilizer ↥H ((1 : G) : G ⧸ K)
    rw [hstab] at this
    rw [← horb, Nat.card_coe_set_eq, ← this]
    rfl
  have h2 := Subgroup.relIndex_mul_card K H
  rw [inf_comm K H] at h2
  rw [← Nat.card_coe_set_eq, h1, himg]
  calc Nat.card ↥K * K.relIndex H * Nat.card ↥(H ⊓ K)
      = Nat.card ↥K * (K.relIndex H * Nat.card ↥(H ⊓ K)) := Nat.mul_assoc _ _ _
    _ = Nat.card ↥H * Nat.card ↥K := by rw [h2, Nat.mul_comm]

end CFSG.OddStandard.SmallF3.HarrisU33.S4B
