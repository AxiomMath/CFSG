module

public import Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Index

namespace CFSG.GroupTheory
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem relIndex_sup_eq_relIndex_inf_ctl {N B : Subgroup G}
    (hB : B ≤ normalizer (N : Set G)) : B.relIndex (N ⊔ B) = (N ⊓ B).relIndex N := by
  have h1 : (B ⊓ N).relIndex B * B.relIndex (N ⊔ B) = (B ⊓ N).relIndex (N ⊔ B) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left le_sup_right
  have h2 : (B ⊓ N).relIndex N * N.relIndex (N ⊔ B) = (B ⊓ N).relIndex (N ⊔ B) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right le_sup_left
  have h3 : N.relIndex (N ⊔ B) = (B ⊓ N).relIndex B := by
    rw [sup_comm, relIndex_sup_of_le_normalizer_ctl hB, Subgroup.inf_relIndex_left]
  have h4 : 0 < (B ⊓ N).relIndex B :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := (B ⊓ N).subgroupOf B))
  have h5 : B.relIndex (N ⊔ B) = (B ⊓ N).relIndex N :=
    Nat.eq_of_mul_eq_mul_left h4 (by rw [h1, ← h2, h3, mul_comm])
  rw [h5, inf_comm]

end CFSG.GroupTheory

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public lemma inv_mul_mem_of_relIndex_le_two [Finite G] {I N : Subgroup G}
    (hidx : I.relIndex N ≤ 2) {x y : G} (hx : x ∈ N) (hy : y ∈ N) (hxI : x ∉ I)
    (hyI : y ∉ I) : x⁻¹ * y ∈ I := by
  have hxI' : (⟨x, hx⟩ : N) ∉ I.subgroupOf N := by
    simpa only [Subgroup.mem_subgroupOf] using hxI
  have hyI' : (⟨y, hy⟩ : N) ∉ I.subgroupOf N := by
    simpa only [Subgroup.mem_subgroupOf] using hyI
  have hK : (I.subgroupOf N).index ≤ 2 := hidx
  have h := inv_mul_mem_of_index_le_two (A := N) (K := I.subgroupOf N) hK
    (x := (⟨x, hx⟩ : N)) (y := (⟨y, hy⟩ : N)) hxI' hyI'
  simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using h

end CFSG.OddStandard.SmallF3.Omega
