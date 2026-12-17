module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoHypNF
import CFSG.LocalAnalysis.ComponentClassification.AS76bExistBasic
import CFSG.LocalAnalysis.ComponentClassification.StandardSubgroupAPI

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.Open
open CFSG.ComponentClassification.AschbacherTightEmbedding
open CFSG.ComponentClassification.RankTwoStandard
open scoped MatrixGroups

public theorem center_eq_bot_of_rankTwoHypNF {G : Type} [Group G] [Finite G] {A : Subgroup G}
    (hH : RankTwoHypNF G A) (hO : standardComponentOddCore G = ⊥) : center G = ⊥ := by
  by_cases hodd : Odd (Nat.card (center G))
  · have h : center G ≤ standardComponentOddCore G := le_sSup ⟨inferInstance, hodd⟩
    rw [hO] at h
    exact le_bot_iff.mp h
  · exfalso
    apply hH.not_normal
    have htight := standardComponentIsStandard.tightlyEmbedded_centralizer hH.standard
    rw [← normalizer_eq_top_iff, ← AS76b.normalizer_centralizer_eq hH.standard, eq_top_iff]
    intro g _
    by_contra hg
    have h := htight.2 g hg
    have hZK : center G ≤ Subgroup.centralizer (A : Set G) := fun z hz =>
      mem_centralizer_iff.mpr fun a _ => (mem_center_iff.mp hz a)
    have hle : center G ≤ Subgroup.centralizer (A : Set G) ⊓
        rightConjugate (Subgroup.centralizer (A : Set G)) g := by
      refine le_inf hZK fun z hz => (mem_rightConjugate_iff _ _ _).mpr ?_
      rw [mem_center_iff.mp hz g, mul_inv_cancel_right]
      exact hZK hz
    exact hodd (h.of_dvd_nat (Subgroup.card_dvd_of_le hle))

end CFSG.ComponentClassification.AS81
