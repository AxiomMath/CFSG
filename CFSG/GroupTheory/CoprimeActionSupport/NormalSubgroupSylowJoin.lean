module

public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.GroupTheory.CoprimeActionSupport.NormalSubgroupSylowJoin

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_sup_mul_card_inf {H K : Subgroup G} (h : H ≤ Subgroup.normalizer (K : Set G)) :
    Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have hr : K.relIndex H = K.relIndex (H ⊔ K) := by
    let := Subgroup.normal_subgroupOf_of_le_normalizer h
    let := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
    exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient H K h).toEquiv
  have h1 := Subgroup.relIndex_mul_card K H
  have h2 := Subgroup.relIndex_mul_card K (H ⊔ K)
  rw [inf_eq_left.mpr (le_sup_right : K ≤ H ⊔ K)] at h2
  rw [inf_comm] at h1
  rw [← h2, ← h1, hr]
  ring

end CFSG.GroupTheory.CoprimeActionSupport.NormalSubgroupSylowJoin

end

namespace CFSG.StandardType.E6QTwo
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {K : Type} [Field K] [Finite K] {Bs : Subgroup G} {L : Subgroup G}

public theorem e6QTwoN_index_eq
    (hBZ : Bs ≤ Subgroup.normalizer
    ((L ⊓ Subgroup.centralizer (L : Set G)) : Set G)) :
    (Bs.subgroupOf (Bs ⊔ (L ⊓ Subgroup.centralizer (L : Set G)))).index =
      ((Bs ⊓ (L ⊓ Subgroup.centralizer (L : Set G))).subgroupOf
        (L ⊓ Subgroup.centralizer (L : Set G))).index := by
  set Z : Subgroup G := L ⊓ Subgroup.centralizer (L : Set G)
  have hsup : Nat.card ↥(Bs ⊔ Z) * Nat.card ↥(Bs ⊓ Z) = Nat.card ↥Bs * Nat.card ↥Z :=
    CFSG.GroupTheory.CoprimeActionSupport.NormalSubgroupSylowJoin.card_sup_mul_card_inf hBZ
  have h1 : (Bs.subgroupOf (Bs ⊔ Z)).index * Nat.card ↥Bs = Nat.card ↥(Bs ⊔ Z) := by
    have h := Subgroup.relIndex_mul_card (H := Bs) (K := Bs ⊔ Z)
    rwa [inf_eq_left.mpr le_sup_left] at h
  have h2 : ((Bs ⊓ Z).subgroupOf Z).index * Nat.card ↥(Bs ⊓ Z) = Nat.card ↥Z := by
    have h := Subgroup.relIndex_mul_card (H := Bs ⊓ Z) (K := Z)
    rw [show (Bs ⊓ Z) ⊓ Z = Bs ⊓ Z from by rw [inf_assoc, inf_idem]] at h
    exact h
  have hpos : 0 < Nat.card ↥(Bs ⊓ Z) := Nat.card_pos
  have hpos2 : 0 < Nat.card ↥Bs := Nat.card_pos
  have step : (Bs.subgroupOf (Bs ⊔ Z)).index * Nat.card ↥Bs =
      ((Bs ⊓ Z).subgroupOf Z).index * Nat.card ↥Bs := by
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc (Bs.subgroupOf (Bs ⊔ Z)).index * Nat.card ↥Bs * Nat.card ↥(Bs ⊓ Z)
        = Nat.card ↥(Bs ⊔ Z) * Nat.card ↥(Bs ⊓ Z) := by rw [h1]
      _ = Nat.card ↥Bs * Nat.card ↥Z := hsup
      _ = Nat.card ↥Bs * (((Bs ⊓ Z).subgroupOf Z).index * Nat.card ↥(Bs ⊓ Z)) := by rw [h2]
      _ = ((Bs ⊓ Z).subgroupOf Z).index * Nat.card ↥Bs * Nat.card ↥(Bs ⊓ Z) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos2 step

end CFSG.StandardType.E6QTwo
