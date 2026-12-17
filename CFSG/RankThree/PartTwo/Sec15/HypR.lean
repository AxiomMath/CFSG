module

public import CFSG.RankThree.PartTwo.Sec14.Std
public import CFSG.RankThree.PartTwo.Sec14.Notation

public section

namespace CFSG.RankThree.PartTwo.Sec15

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
  CFSG.RankThree.PartTwo.Sec13 CFSG.RankThree.PartTwo.Sec14
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

@[expose] def graphRel (V B : Subgroup G) : Prop :=
  ∃ F ∈ omegaA V, F ≤ B

@[expose] def reachE (V : Subgroup G) : Set (Subgroup G) :=
  {B | B ∈ partTwoE G ∧
    Relation.ReflTransGen (fun X Y => X ∈ partTwoE G ∧ Y ∈ partTwoE G ∧ graphRel X Y) V B}

@[expose] def HypR (A : Subgroup G) : Prop :=
  (∀ B ∈ reachE A, B ∉ partTwoT G) ∧ Chosen136 A

structure Sec15R (G : Type) [Group G] [Finite G] (A : Subgroup G) (c : G) (L : Subgroup G) :
    Prop extends Sec14Std G A c L where
  hypR : HypR A

omit [Finite G] in
theorem mem_of_mem_partTwoF {E : Subgroup G} (hE : E ∈ partTwoF G) {a : G} (ha3 : a ^ 3 = 1)
    (haE : E ≤ Subgroup.centralizer ({a} : Set G)) : a ∈ E := by
  have hsup := LocalAnalysis.GLTheoremA.rk2_isElemAbelian_sup_zpowers hE.1 ha3 fun e he =>
    Subgroup.mem_centralizer_singleton_iff.mp (haE he)
  rw [← hE.2.1 _ hsup le_sup_left]
  exact (le_sup_right : Subgroup.zpowers a ≤ E ⊔ Subgroup.zpowers a) (Subgroup.mem_zpowers a)

theorem hypT_of_mem_reachE (hG : TheoremFourHyp G) (hS : partTwoS G = ∅) {A : Subgroup G}
    (hR : HypR A) {V : Subgroup G} (hV : V ∈ reachE A) : HypT V := by
  have hFE : partTwoF G = partTwoE G := (hG.partTwoF_eq_partTwoE hS).1
  refine ⟨hV.1, hR.1 V hV, fun a ha => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro E ⟨hET, hEa⟩
  have hEE : E ∈ partTwoE G := hET.1
  have ha3 : a ^ 3 = 1 := by
    have h := (zpowers_mem_omegaA_iff.mp ha).2.1
    rw [Nat.card_zpowers] at h
    rw [← h]
    exact pow_orderOf_eq_one a
  have haE : a ∈ E := mem_of_mem_partTwoF (hFE ▸ hEE) ha3 hEa
  have hVE : graphRel V E := ⟨Subgroup.zpowers a, ha, Subgroup.zpowers_le.mpr haE⟩
  exact hR.1 E ⟨hEE, hV.2.tail ⟨hV.1, hEE, hVE⟩⟩ hET

end CFSG.RankThree.PartTwo.Sec15
