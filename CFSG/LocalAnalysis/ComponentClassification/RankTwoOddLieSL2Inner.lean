module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoOddLieSL2Three
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherKnownGroupLemma38
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherFactsL2Core
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.ComponentClassification.RankTwoOddLie

open Subgroup CFSG.Open CFSG.ComponentClassification.AS76b CFSG.ClassicalInvolution
  CFSG.ComponentClassification.AschbacherKnownGroup
open scoped MatrixGroups commutatorElement

variable {F : Type*} [Field F]

theorem isQuasisimple_sl2 [Finite F] (h4 : 4 ≤ Nat.card F) : Open.IsQuasisimple SL(2, F) :=
  ⟨(sl2_isPerfect h4).commutator_eq_top, Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4⟩

theorem hasDihedralSylowTwo_of_gw {G : Type*} [Group G] [Finite G]
    (h : CFSG.GorensteinWalter.HasDihedralSylowTwo G) : HasDihedralSylowTwo G := by
  obtain ⟨S⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨m, hm, ⟨e⟩⟩ := h S
  refine ⟨S, m + 1, by omega, ⟨?_⟩⟩
  rw [Nat.add_sub_cancel]
  exact e

variable {H : Type} [Group H] {B T X : Subgroup H}

theorem Hyp46.not_le_centralizerJoin [Finite H] (h : Hyp46 B T X)
    (hBX : ¬ B ≤ normalizer (X : Set H)) {U : Subgroup H} (hUT : U ≤ T) :
    ¬ B ≤ centralizerJoin U B := fun hle => hBX (hle.trans (iSup₂_le fun _ hu => iSup_le fun hu1 =>
      (inf_le_inf_right _ le_sup_right).trans (h.inf_centralizer_le_of_mem (hUT hu) hu1)))

theorem Hyp46.exists_isFourGroup_mem [Finite H] (h : Hyp46 B T X) {t : H} (ht : t ∈ T)
    (ht1 : t ≠ 1) : ∃ U : Subgroup H, U ≤ T ∧ IsFourGroup U ∧ t ∈ U := by
  obtain ⟨s, hs, hs1, hst⟩ := h.exists_ne ht
  refine ⟨closure ({t, s} : Set H), ?_, Lemma38.isFourGroup_closure_pair (h.elem.2 t ht)
    (h.elem.2 s hs) ht1 hs1 (Ne.symm hst)
    (congrArg Subtype.val (h.elem.1.is_comm.comm ⟨t, ht⟩ ⟨s, hs⟩)), subset_closure (by simp)⟩
  rw [closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact ht
  · exact hs

theorem Hyp46.le_sup_centralizer_of_sl2 [Finite H] [Finite F] (h : Hyp46 B T X)
    (e : B ≃* SL(2, F)) (hF : Odd (Nat.card F)) (h5 : 5 ≤ Nat.card F) :
    T ≤ B ⊔ centralizer (B : Set H) := by
  have hBq : Open.IsQuasisimple B := RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e.symm (isQuasisimple_sl2 (by omega))
  have hd : HasDihedralSylowTwo (B ⧸ center B) :=
    CGT.PushingUpLit.SolKAb.hasDihedralSylowTwo_transfer (QuotientGroup.congr _ _ e (center_map_mulEquiv e)).symm
      (hasDihedralSylowTwo_of_gw (CFSG.GorensteinWalter.psl2_odd_hasDihedralSylowTwo_model F
        (ABGLocalTools.isOddPrimePower_card hF)))
  have hz : (Nat.card (center B)).factorization 2 ≤ 1 := by
    rw [natCard_center_of_equiv_sl2 hF e, Nat.Prime.factorization_self Nat.prime_two]
  have hBX : ¬ B ≤ normalizer (X : Set H) := by
    intro hBX
    have hTC := h.le_centralizer_of_le_normalizer e hF h.le_normalizer hBX
    have hT1 : T = ⊥ := by rw [← h.faithful]; exact (inf_eq_left.mpr hTC).symm
    have := h.four_le
    rw [hT1, Subgroup.card_bot] at this
    omega
  intro t ht
  by_cases ht1 : t = 1
  · rw [ht1]; exact one_mem _
  obtain ⟨U, hUT, hU, htU⟩ := h.exists_isFourGroup_mem ht ht1
  exact (FactsL2.dihedral_cover_generation_holds H B U hBq hd hz (hUT.trans h.le_normalizer) hU
    (h.not_le_centralizerJoin hBX hUT)).2 htU

theorem Hyp46.false_of_sl2 [Finite H] [Finite F] (h : Hyp46 B T X) (e : B ≃* SL(2, F))
    (hF : Odd (Nat.card F)) : False := by
  by_cases h3 : Nat.card F = 3
  · exact h.false_of_sl2_three e h3
  · have h5 : 5 ≤ Nat.card F := by
      have h2 : 2 ≤ Nat.card F := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      rcases hF with ⟨m, hm⟩
      omega
    exact h.false_of_centralInv_mem e hF
      (h.centralInv_mem_of_le_sup e hF (h.le_sup_centralizer_of_sl2 e hF h5))

end CFSG.ComponentClassification.RankTwoOddLie
