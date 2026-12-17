module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenFixHalfShapeA
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154AssemblyCNAFree

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

theorem s16fh_nonthin_alt_concl163 (D : Data G) {V₀ V L : Subgroup G}
    (hV : IsElemAbelian 2 V) (hs : 1 < s15 D.M V₀ V hV L)
    (hcomp : IsComponentOf (lBar V₀ V hV L) (Mbar D.M V₀ V hV))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hr : 2 ≤ CFSG.Open.pRank q (lBar V₀ V hV L))
    (h : Concl163 D V₀ V hV L) :
    ∃ n : ℕ, 6 ≤ n ∧ n ≤ 8 ∧ UC22.IsAlt ↥(lBar V₀ V hV L) n ∧
      SumOfNat (fun H U Z => AlternatingNatural H U Z n) (lStar D.M V₀ V hV L)
        (wStar D.M V₀ V hV L) ⊥ 2 := by
  rcases h with h162 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · exact s16fh_nonthin_alt_concl162 D hV hs hcomp hq hq2 hr h162
  · obtain ⟨hL3, -, -⟩ := h1
    exact (s16h_false_of_pRank_top_le_one
      (s16h_pRank_le_one_of_isAlt_five_or_isL3_one hq hq2 (Or.inr hL3)) hr).elim
  · obtain ⟨-, -, hs1⟩ := h2
    exact absurd hs1 (by omega)
  · obtain ⟨hOm, -, -, -⟩ := h3
    exact (s16h_false_of_pRank_top_le_one
      (s16h_pRank_le_one_of_isOmegaMinus_four hq hq2 hOm (by norm_num)) hr).elim
  · obtain ⟨hL2, -, -⟩ := h4
    exact (s16h_false_of_pRank_top_le_one
      (s16h_pRank_le_one_of_isL2 hq hq2 hL2) hr).elim
  · obtain ⟨hshape, -⟩ := h5
    rcases hshape with ⟨hL3, -⟩ | ⟨hA5, -⟩
    · exact (s16h_false_of_pRank_top_le_one
        (s16h_pRank_le_one_of_isAlt_five_or_isL3_one hq hq2 (Or.inr hL3)) hr).elim
    · exact (s16h_false_of_pRank_top_le_one
        (s16h_pRank_le_one_of_isAlt_five_or_isL3_one hq hq2 (Or.inl hA5)) hr).elim
  · obtain ⟨-, -, hs1, -, -⟩ := h6
    exact absurd hs1 (by omega)
  · obtain ⟨-, hL3, -, -⟩ := h7
    exact (s16h_false_of_pRank_top_le_one
      (s16h_pRank_le_one_of_isAlt_five_or_isL3_one hq hq2 (Or.inr hL3)) hr).elim
  · obtain ⟨-, -, hs1, -⟩ := h8
    exact absurd hs1 (by omega)
  · obtain ⟨hcyc, -⟩ := h9
    exact (s16h_false_of_isCyclicOrd_of_quasisimple hcomp.2.2 hcyc).elim
  · obtain ⟨hE, -⟩ := h10
    exact (s16h_false_of_isElemAbelianOfRank hcomp.2.2 hE).elim
  · obtain ⟨r, hE, -⟩ := h11
    exact (s16h_false_of_isElemAbelianOfRank hcomp.2.2 hE).elim
  · obtain ⟨hcyc, -⟩ := h12
    exact (s16h_false_of_isCyclicOrd_of_quasisimple hcomp.2.2 hcyc).elim

theorem s16fh_nonthin_alt (D : Data G) (h163 : R16_3FComp D) {V₀ V L : Subgroup G}
    (h : Setting16 D V₀ V L) (hc : Conc4_136 D V₀ V h.hyp151.isElemAbelian L)
    (hs : 1 < s15 D.M V₀ V h.hyp151.isElemAbelian L)
    (hcomp : IsComponentOf (lBar V₀ V h.hyp151.isElemAbelian L)
      (Mbar D.M V₀ V h.hyp151.isElemAbelian))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hr : 2 ≤ CFSG.Open.pRank q (lBar V₀ V h.hyp151.isElemAbelian L)) :
    ∃ n : ℕ, 6 ≤ n ∧ n ≤ 8 ∧ UC22.IsAlt ↥(lBar V₀ V h.hyp151.isElemAbelian L) n ∧
      SumOfNat (fun H U Z => AlternatingNatural H U Z n)
        (lStar D.M V₀ V h.hyp151.isElemAbelian L)
        (wStar D.M V₀ V h.hyp151.isElemAbelian L) ⊥ 2 := by
  have hV := h.hyp151.isElemAbelian
  exact s16fh_nonthin_alt_concl163 D hV hs hcomp hq hq2 hr
    (s16h_concl163_of_concl163F hs (h163 V₀ V L hV h hc hs hcomp ⟨q, hq, hq2, hr⟩))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end
