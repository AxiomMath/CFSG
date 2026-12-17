module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FactsS
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup CFSG.Open CFSG.OddStandard.HigherRank.G2Three
  CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

theorem A_facts {Γ : Type} [Group Γ] [Finite Γ] (fr : Frame Γ) (h : fr.Fact14) :
    Nat.card ↥fr.A = 32 ∧ (∀ a ∈ fr.A, ∀ b ∈ fr.A, ⁅a, b⁆ ∈ fr.Z) ∧
      (∀ a ∈ fr.A, a ^ 2 ∈ fr.Z) ∧ (∃ a ∈ fr.A, ∃ b ∈ fr.A, a * b ≠ b * a) ∧ fr.z ∈ fr.A ∧
      orderOf fr.z = 2 ∧ cen fr.A = fr.Z := by
  obtain ⟨-, ⟨hU, hV, hcomm, hsup, hinf, hext, -⟩, -⟩ := h
  obtain ⟨hAcard, hcen2, hcommut, hsq⟩ := hext
  have hA32 : Nat.card ↥fr.A = 32 := by
    rw [hAcard]
    norm_num
  obtain ⟨eU⟩ := hU
  obtain ⟨eV⟩ := hV
  have hcardU : Nat.card ↥(closure {fr.a₁, fr.b₁} : Subgroup Γ) = 8 := by
    rw [Nat.card_congr eU.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hcardV : Nat.card ↥(closure {fr.a₂, fr.b₂} : Subgroup Γ) = 8 := by
    rw [Nat.card_congr eV.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hprod := k3_card_sup_mul_card_inf
    (closure {fr.a₁, fr.b₁} : Subgroup Γ) (closure {fr.a₂, fr.b₂} : Subgroup Γ) hcomm
  have hZcard : Nat.card ↥fr.Z = 2 := by
    rw [hsup, hinf, hcardU, hcardV, hA32] at hprod
    norm_num at hprod
    omega
  have hb₁A : fr.b₁ ∈ fr.A := by
    show fr.b₁ ∈ closure ({fr.a₁, fr.b₁, fr.a₂, fr.b₂} : Set Γ)
    exact Subgroup.subset_closure (by simp)
  have hzA : fr.z ∈ fr.A := by
    rw [SFrame.z]
    exact Subgroup.pow_mem fr.A hb₁A 2
  have hz_cen : fr.z ∈ cen fr.A := by
    rw [SFrame.z]
    exact hsq fr.b₁ hb₁A
  have hZle : fr.Z ≤ cen fr.A := by
    rw [SFrame.Z]
    exact Subgroup.zpowers_le.mpr hz_cen
  have hZeq : fr.Z = cen fr.A := by
    refine Subgroup.eq_of_le_of_card_ge hZle ?_
    rw [hcen2, hZcard]
  refine ⟨hA32, ?_, ?_, ?_, hzA, ?_, hZeq.symm⟩
  · intro a ha b hb
    have hmem : ⁅a, b⁆ ∈ ⁅fr.A, fr.A⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [hcommut] at hmem
    rwa [hZeq]
  · intro a ha
    have hmem : a ^ 2 ∈ cen fr.A := hsq a ha
    rwa [hZeq]
  · by_contra hnab
    have hab : ∀ a ∈ fr.A, ∀ b ∈ fr.A, a * b = b * a := fun a ha b hb => by
      by_contra hne
      exact hnab ⟨a, ha, b, hb, hne⟩
    have hbot : ⁅fr.A, fr.A⁆ ≤ (⊥ : Subgroup Γ) := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hab a ha b hb
    have hcenbot : cen fr.A = ⊥ := bot_unique (hcommut ▸ hbot)
    have : Nat.card (cen fr.A) = 1 := by rw [hcenbot]; exact Subgroup.card_bot
    omega
  · have h1 : orderOf fr.z = Nat.card ↥fr.Z := by
      rw [SFrame.Z]
      exact (Nat.card_zpowers (a := fr.z)).symm
    exact h1.trans hZcard

end CFSG.OddStandard.HigherRank.YamadaG23
