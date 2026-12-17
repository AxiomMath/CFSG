
module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeBasicBase
public import CFSG.Quasithin.Vol2.Ch1Rank
public import CFSG.Quasithin.Vol2.Ch1List

public section

namespace CFSG.QuasithinUnique.Vol2Native

open CFSG.Open
open CFSG.Quasithin hiding lemma_1_2_1_one lemma_1_2_1_two lemma_1_2_1_three lemma_1_2_2_b
  Lemma122A lemma_1_2_4_exists lemma_1_2_4_unique lemma_1_2_4_existsUnique lemma_1_2_4_normal
  lemma_1_2_4_list normal_conjClosure_of_pCoreOf_ne_bot

section Ambient

variable {G : Type} [Group G] [Finite G]

theorem lemma_1_2_1_three (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h38 : A38ForSQTKCat)
    {H L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hL : L ∈ cComp H) :
    (L.subgroupOf H).Normal ∨
      (Set.ncard (conjSubgroupsBy H L) = 2 ∧ A38Types (↥L ⧸ CFSG.pCore 2 ↥L)) :=
  have hQ := sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH
  Quasithin.lemma_1_2_1_three_of_a3_sq (h37 _ hQ) (h38 _ hQ) hL

@[expose] def Lemma122A : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    QTKECore G → ∀ H L : Subgroup G, pCoreOf 2 H ≠ ⊥ → L ∈ cComp H → ∀ p : ℕ, p.Prime → p ≠ 2 →
      Set.ncard (conjSubgroupsBy H L) = 2 → p ∣ Nat.card (↥L ⧸ CFSG.pCore 2 ↥L) →
        Subgroup.closure {x : G | x ∈ H ∧ ∃ k : ℕ, orderOf x = p ^ k} = conjClosure L H

theorem lemma_1_2_2_b (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h38 : A38ForSQTKCat)
    (hrank : Lemma122Rank) {H L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hL : L ∈ cComp H)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : CFSG.Open.pRank p L = 2) :
    (L.subgroupOf H).Normal := by
  rcases lemma_1_2_1_three hK h37 h38 hH hL with hn | ⟨-, htypes⟩
  · exact hn
  · exfalso
    have h1 := hrank _ htypes p hp hp2
    rw [pRank_modO2_eq L hp hp2, hm] at h1
    omega

theorem lemma_1_2_4_normal (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h38 : A38ForSQTKCat)
    {H S B L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H) (hB : B ∈ lFamily S)
    (hBL : B ≤ L) (hL : L ∈ cComp H) (hSB : S ≤ Subgroup.normalizer (B : Set G)) :
    (L.subgroupOf H).Normal :=
  have hQ := sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH
  Quasithin.lemma_1_2_4_normal_of_a3_sq (h37 _ hQ) (h38 _ hQ) hS hB hBL hL hSB

theorem lemma_1_2_4_list (hK : LocalSQTK G) (h312 : A312ForSQTKCat) {H S B L : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H) (hBH : B ≤ H) (hB : B ∈ lFamily S)
    (hL : L ∈ cComp H) (hBL : B ≤ L) :
    modO2Image H B = modO2Image H L ∨ A312Case (modO2Image H B) (modO2Image H L) ∨
      A312Nonquasi (modO2Image H B) (modO2Image H L) :=
  Quasithin.lemma_1_2_4_list_of_a3_sq (h312 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH)) hS hBH hB hL hBL

end Ambient

end CFSG.QuasithinUnique.Vol2Native
