module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.GroupTheory.GroupAction.Basic

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
variable {G : Type*} [Group G] {V : Subgroup G} {t : G}

public theorem card_sup_zpowers_eq [Finite G] (ht : t * t = 1) (htN : t ∈ normalizer (V : Set G))
    (htV : t ∉ V) : Nat.card (V ⊔ zpowers t : Subgroup G) = 2 * Nat.card V := by
  have hle : V ≤ V ⊔ zpowers t := le_sup_left
  have hidx : (V.subgroupOf (V ⊔ zpowers t)).index = 2 := by
    rw [index_eq_two_iff]
    refine ⟨⟨t, Subgroup.mem_sup_right (mem_zpowers t)⟩, fun b => ?_⟩
    rw [mem_subgroupOf, mem_subgroupOf, coe_mul]
    rcases diag_mem_sup_zpowers ht htN b.2 with h | h
    · refine Or.inr ⟨h, fun hbt => htV ?_⟩
      simpa using V.mul_mem (V.inv_mem h) hbt
    · refine Or.inl ⟨h, fun hb => htV ?_⟩
      simpa using V.mul_mem (V.inv_mem hb) h
  have h := card_mul_index (V.subgroupOf (V ⊔ zpowers t))
  rw [hidx, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at h
  rw [← h, mul_comm]

end CFSG.SeitzReduction.LinearPilot
