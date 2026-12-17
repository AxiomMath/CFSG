module

public import CFSG.GH74.GLS.TwoThin.Reduction
import CFSG.Assembly.OddCoreElimination.TwoGroups
import CFSG.Assembly.OddCoreElimination.Transfer
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.NormalFourGeometry
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Assembly.OddCoreElimination.TwoGroups
import CFSG.Shared.Assembly.OddCoreElimination.TwoGroups_2
import CFSG.Shared.LocalAnalysis.RankThreeCoreUniqueness.CoprimeQuotientRank

public section

namespace CFSG.Assembly.Dichotomy

variable {G : Type*} [Group G]

variable [Finite G]

private theorem tt_three_le_pRank_centralizer_of_mem {S A : Subgroup G} (hS : IsPGroup 2 S)
    (h3 : 3 ≤ pRank 2 S) (hAS : A ≤ S) (hSA : S ≤ Subgroup.normalizer (A : Set G))
    (hA : IsElemAbelian 2 A) (hA4 : Nat.card A = 4) {w : G}
    (hw : w ∈ S ⊓ Subgroup.centralizer (A : Set G)) (hw2 : orderOf w = 2) :
    3 ≤ pRank 2 (S ⊓ Subgroup.centralizer ({w} : Set G)) := by
  by_cases hwA : w ∈ A
  · obtain ⟨E, hES, hE, hE8⟩ := exists_elemAbelian_eight h3
    refine (three_le_pRank_inf_centralizer hS hAS hSA hA hA4 hES hE hE8).trans
      (CFSG.SectionRank.pRank_mono one_lt_two (inf_le_inf_left S ?_))
    exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hwA)
  · have hcomm : A ≤ Subgroup.centralizer (Subgroup.zpowers w : Set G) :=
      Subgroup.le_centralizer_iff.mpr (Subgroup.zpowers_le.mpr hw.2)
    obtain ⟨E, -, hwE, hE, hE8, hEle⟩ :=
      CFSG.LargeEvenClassification.Helpers.commuting_disjoint_elementary_product
        (firstRank := 2) (secondRank := 1) A (Subgroup.zpowers w) hA
        (CFSG.ProperTwoGeneratedCore.involution_zpowers_elementary w hw2) (by simpa using hA4)
        (by simp [hw2]) hcomm
        (CFSG.ProperTwoGeneratedCore.involution_zpowers_disjoint A w hw2 hwA)
    refine CFSG.SectionRank.le_pRank one_lt_two (le_inf ?_ ?_) hE hE8
    · exact hEle.trans (sup_le hAS (Subgroup.zpowers_le.mpr hw.1))
    · exact LocalAnalysis.EvenBN.TrialityD4.le_centralizer_of_isElemAbelian_D4 hE (hwE (Subgroup.mem_zpowers w))

end CFSG.Assembly.Dichotomy

namespace CFSG.Assembly.Dichotomy

variable {G : Type} [Group G] [Finite G]

theorem tt_two_le_pRank_involution_centralizer (hperf : commutator G = ⊤) (hrank : 3 ≤ twoRank G)
    (x : G) (hx : orderOf x = 2) : 3 ≤ pRank 2 (Subgroup.centralizer ({x} : Set G)) := by
  obtain ⟨S⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hS : IsPGroup 2 (S : Subgroup G) := S.isPGroup
  have hS3 : 3 ≤ pRank 2 (S : Subgroup G) := (ProperTwoGeneratedCore.sylow_two_rank_eq S).symm ▸ hrank
  obtain ⟨A, hAS, hSA, hA, hA4⟩ := exists_normal_four_of_three_le_pRank hS hS3
  have hzp : IsPGroup 2 (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx]; simp)
  obtain ⟨g, hg⟩ := tt_exists_map_conj_le_sylow S hzp
  have hx₁S : g⁻¹ * x * g ∈ (S : Subgroup G) := by
    apply hg
    exact ⟨x, Subgroup.mem_zpowers x, by simp⟩
  have hx₁2 : orderOf (g⁻¹ * x * g) = 2 := by
    simpa only [MulAut.conj_apply, inv_inv, hx] using (MulAut.conj g⁻¹).orderOf_eq x
  set S₀ : Subgroup G := (S : Subgroup G) ⊓ Subgroup.centralizer (A : Set G) with hS₀
  have hrel : S₀.relIndex (S : Subgroup G) ≤ 2 := tt_relIndex_centralizer_le_two hS hAS hSA hA hA4
  obtain ⟨h, hh⟩ : ∃ h : G, h⁻¹ * (g⁻¹ * x * g) * h ∈ S₀ := by
    have hrel0 : S₀.relIndex (S : Subgroup G) ≠ 0 := Subgroup.index_ne_zero_of_finite
    by_cases h1 : S₀.relIndex (S : Subgroup G) = 1
    · refine ⟨1, ?_⟩
      have hle : (S : Subgroup G) ≤ S₀ := Subgroup.relIndex_eq_one.mp h1
      simpa using hle hx₁S
    · have h2 : S₀.relIndex (S : Subgroup G) = 2 := by omega
      exact derivedInvolutionTransfer G S S₀ inf_le_left h2 _ (hperf ▸ Subgroup.mem_top _) hx₁2
  have hx₂2 : orderOf (h⁻¹ * (g⁻¹ * x * g) * h) = 2 := by
    simpa only [MulAut.conj_apply, inv_inv, hx₁2] using (MulAut.conj h⁻¹).orderOf_eq (g⁻¹ * x * g)
  have h3c := tt_three_le_pRank_centralizer_of_mem hS hS3 hAS hSA hA hA4 hh hx₂2
  have hcalc : h⁻¹ * (g⁻¹ * x * g) * h = (g * h)⁻¹ * x * (g * h) := by group
  rw [hcalc] at h3c
  exact h3c.trans ((CFSG.SectionRank.pRank_mono one_lt_two inf_le_right).trans
    (pRank_centralizer_conj_le (g * h) x))

end CFSG.Assembly.Dichotomy

namespace CFSG.GH74.GLS.TwoThin

open Subgroup
open scoped commutatorElement

theorem pRank_two_subgroup_eq_open {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    pRank 2 ↥H = CFSG.Open.pRank 2 H :=
  (CFSG.SectionRank.pRank_eq_open_pRank_top 2 ↥H).trans
    (CFSG.RankThreeCoreUniqueness.Helpers.pRank_subgroup_eq_internal_top 2 (by decide) H).symm

theorem rankThreeCentralizers : RankThreeCentralizers := by
  intro G _ _ hs hn h3 x hx
  have hperf : commutator G = ⊤ := commutator_eq_top_of_simple hs hn
  have h3' : 3 ≤ CFSG.Assembly.twoRank G := by
    have : 3 ≤ CFSG.Open.twoRank G := by
      rw [← pRank_two_eq_twoRank G]
      exact h3
    exact this
  have := CFSG.Assembly.Dichotomy.tt_two_le_pRank_involution_centralizer hperf h3' x hx
  rw [pRank_two_subgroup_eq_open]
  exact this

end CFSG.GH74.GLS.TwoThin
