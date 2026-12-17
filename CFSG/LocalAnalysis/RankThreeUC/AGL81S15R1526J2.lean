module

import CFSG.LocalAnalysis.RankThreeUC.AGL81S15R1526P0c
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SectionRank.PRank
public import CFSG.RankThree.PartOne.S12.InputsSec15
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

open CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData CFSG.AGLEmbedding CFSG.Open Subgroup KFactsPair
open scoped commutatorElement

section Row28NonG

variable {G : Type} [Group G] [Finite G]

theorem gamma_D_le_M_aux4 {Y : Type} [Group Y] [Finite Y] {Q K : Subgroup Y} (hK : Nat.card K = 3)
    (hQK : Q ≤ K) (hQ : Q ≠ ⊥) : Q = K := by
  have hdvd : Nat.card Q ∣ 3 := hK ▸ Subgroup.card_dvd_of_le hQK
  have hne : Nat.card Q ≠ 1 := fun h => hQ (Subgroup.card_eq_one.1 h)
  have h3 : Nat.card Q = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
    · exact absurd h hne
    · exact h
  exact Subgroup.eq_of_le_of_card_ge hQK (by omega)

omit [Finite G] in
theorem gamma_D_le_M_aux5 {M : Subgroup G} {x : ↥M} (hx : orderOf x = 7) {S : Set G}
    (hxS : ∀ s ∈ S, (x : G) * s = s * (x : G)) :
    7 ∣ Nat.card ↥(M ⊓ Subgroup.centralizer S) := by
  have hle : Subgroup.zpowers (x : G) ≤ M ⊓ Subgroup.centralizer S := by
    rw [Subgroup.zpowers_le]
    refine Subgroup.mem_inf.2 ⟨x.2, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (hxS y hy).symm
  have hc : Nat.card (Subgroup.zpowers (x : G)) = 7 := by
    rw [Nat.card_zpowers]
    have : orderOf (x : G) = orderOf x := Subgroup.orderOf_coe x
    rw [this, hx]
  rw [← hc]
  exact Subgroup.card_dvd_of_le hle

theorem gamma_D_le_M_gen {M : Subgroup G}
    (hs7 : CFSG.RankThree.PartOne.IsStronglyPEmbedded 7 M) {A B : Subgroup ↥M}
    (hA3 : Nat.card A = 3) (hB3 : Nat.card B = 3)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (_hAB1 : ∀ x ∈ A ⊓ B, x = 1)
    (hNA : Subgroup.normalizer ((A.map M.subtype : Subgroup G) : Set G) ≤ M)
    (hNB : Subgroup.normalizer ((B.map M.subtype : Subgroup G) : Set G) ≤ M)
    (hC : ∀ a ∈ A, a ≠ 1 → ∀ b ∈ B, b ≠ 1 →
      Subgroup.centralizer ({((a * b : ↥M) : G)} : Set G) ≤ M)
    (hx : ∃ x : ↥M, orderOf x = 7 ∧ (∀ a ∈ A, x * a = a * x) ∧ ∀ b ∈ B, x * b = b * x) :
    CFSG.Open.rankThreeGamma 1 3 ((A ⊔ B).map M.subtype) ≤ M := by
  obtain ⟨x, hx7, hxA, hxB⟩ := hx
  have hxD : ∀ m ∈ A ⊔ B, x * m = m * x := by
    have hle : A ⊔ B ≤ Subgroup.centralizer ({x} : Set ↥M) := by
      refine sup_le (fun a ha => ?_) (fun b hb => ?_)
      · rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff.1 hh]
        exact hxA a ha
      · rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff.1 hh]
        exact hxB b hb
    intro m hm
    exact Subgroup.mem_centralizer_iff.1 (hle hm) x (Set.mem_singleton x)
  have hA'3 : Nat.card (A.map M.subtype) = 3 := by
    rw [Subgroup.card_map_of_injective M.subtype_injective]; exact hA3
  have hB'3 : Nat.card (B.map M.subtype) = 3 := by
    rw [Subgroup.card_map_of_injective M.subtype_injective]; exact hB3
  unfold CFSG.Open.rankThreeGamma CFSG.Open.GLBCore
  refine sSup_le ?_
  rintro N ⟨Q, hQD, hQ1, rfl⟩
  have hQne : Q ≠ ⊥ := UniquenessCase.PartOne.Section8.k89ooy_ne_bot_of_one_le_pRank hQ1
  by_cases hU : ∀ q ∈ Q, q ∈ A.map M.subtype ∨ q ∈ B.map M.subtype
  · rcases le_or_le_of_forall hU with hQA | hQB
    · rw [gamma_D_le_M_aux4 hA'3 hQA hQne]
      exact hNA
    · rw [gamma_D_le_M_aux4 hB'3 hQB hQne]
      exact hNB
  · push Not at hU
    obtain ⟨q, hqQ, hqA, hqB⟩ := hU
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.1 (hQD hqQ)
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_comm hAB hm
    have ha1 : a ≠ 1 := by
      rintro rfl
      exact hqB ⟨b, hb, by simp⟩
    have hb1 : b ≠ 1 := by
      rintro rfl
      exact hqA ⟨a, ha, by simp⟩
    have hcent : Subgroup.centralizer (Q : Set G) ≤ M :=
      (Subgroup.centralizer_le (Set.singleton_subset_iff.2 hqQ)).trans (hC a ha ha1 b hb hb1)
    refine normalizer_le_of_centralizer_le hs7 hcent (gamma_D_le_M_aux5 hx7 ?_)
    intro s hs
    obtain ⟨m', hm', rfl⟩ := Subgroup.mem_map.1 (hQD hs)
    exact congrArg Subtype.val (hxD m' hm')

end Row28NonG

end CFSG.LocalAnalysis.RankThreeUC.S15
