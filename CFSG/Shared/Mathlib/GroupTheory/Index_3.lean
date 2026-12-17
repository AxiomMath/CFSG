module

public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

namespace CFSG.QuasithinUnique.C5
open Subgroup
variable {G : Type*} [Group G]

public theorem relIndex_sup_eq_of_le_normalizer {A B : Subgroup G}
    (h : A ≤ normalizer (B : Set G)) : B.relIndex (A ⊔ B) = B.relIndex A := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer h
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A B h).toEquiv.symm

end CFSG.QuasithinUnique.C5

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec4.M
open Subgroup
variable {G : Type*} [Group G]

public theorem card_sup_mul_card_inf {A B : Subgroup G} (h : B ≤ normalizer (A : Set G)) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  set M := B ⊔ A with hM
  have hBM : B ≤ M := le_sup_left
  have hAM : A ≤ M := le_sup_right
  have : (A.subgroupOf M).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  have hsup : B.subgroupOf M ⊔ A.subgroupOf M = ⊤ :=
    codisjoint_iff.1 (Subgroup.codisjoint_subgroupOf_sup B A)
  have h1 := Subgroup.relIndex_sup_right (H := B.subgroupOf M) (K := A.subgroupOf M)
  rw [hsup, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hBM] at h1
  have h2 := Subgroup.card_mul_index (A.subgroupOf M)
  have h3 : Nat.card ↥(A.subgroupOf M) = Nat.card ↥A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAM).toEquiv
  rw [h1, h3] at h2
  have h4 := Subgroup.relIndex_mul_card A B
  rw [sup_comm] at hM
  rw [← hM, ← h2, mul_assoc, h4]

end CFSG.GH74.GLS.Stage1.Thm3.Sec4.M

namespace CFSG

open Subgroup in
public theorem inv_mul_mem_of_relIndex_two {G : Type} [Group G] {H K : Subgroup G} (h2 : H.relIndex K = 2)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) (hxH : x ∉ H) (hyH : y ∉ H) : x⁻¹ * y ∈ H := by
  have h := Subgroup.mul_mem_iff_of_index_two (H := H.subgroupOf K) h2
    (a := ⟨x⁻¹, inv_mem hx⟩) (b := ⟨y, hy⟩)
  rw [mem_subgroupOf, mem_subgroupOf, mem_subgroupOf] at h
  refine h.mpr ⟨fun h1 => absurd (by simpa using inv_mem h1) hxH, fun h1 => absurd h1 hyH⟩

end CFSG

namespace CFSG.GroupTheory

public theorem card_sup_mul_card_inf_of_normalizes {G : Type} [Group G] {A B : Subgroup G}
    (hB : B ≤ Subgroup.normalizer (A : Set G)) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have hAP : A ≤ A ⊔ B := le_sup_left
  have hBP : B ≤ A ⊔ B := le_sup_right
  have hN : A ⊔ B ≤ Subgroup.normalizer (A : Set G) := sup_le Subgroup.le_normalizer hB
  have : (A.subgroupOf (A ⊔ B)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hAP).mpr hN
  have hsup : B.subgroupOf (A ⊔ B) ⊔ A.subgroupOf (A ⊔ B) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hBP hAP, sup_comm B A, Subgroup.subgroupOf_self]
  have hrel : A.relIndex (A ⊔ B) = (A ⊓ B).relIndex B := by
    have h1 := Subgroup.relIndex_sup_right (B.subgroupOf (A ⊔ B)) (A.subgroupOf (A ⊔ B))
    rw [hsup, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hBP,
      ← Subgroup.inf_relIndex_right A B] at h1
    exact h1
  have h2 := Subgroup.relIndex_mul_card A (A ⊔ B)
  have h3 := Subgroup.relIndex_mul_card (A ⊓ B) B
  rw [inf_eq_left.mpr hAP, hrel] at h2
  rw [inf_eq_left.mpr (inf_le_right : A ⊓ B ≤ B)] at h3
  rw [← h2, ← h3]
  ring

end CFSG.GroupTheory

namespace CFSG

public theorem card_comap_of_surjective {P Q : Type*} [Group P] [Group Q] [Finite P] (f : P →* Q)
    (hf : Function.Surjective f) (H : Subgroup Q) :
    Nat.card (H.comap f) = Nat.card f.ker * Nat.card H := by
  have : Finite Q := Finite.of_surjective f hf
  have h1 := Subgroup.card_mul_index (H.comap f)
  have h2 := Subgroup.card_mul_index H
  have h3 := Subgroup.card_ker_mul_card_range f
  rw [MonoidHom.range_eq_top_of_surjective f hf, Subgroup.card_top] at h3
  rw [Subgroup.index_comap_of_surjective _ hf] at h1
  have hi : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
  rw [h1, ← h3, ← h2, mul_assoc]

end CFSG
