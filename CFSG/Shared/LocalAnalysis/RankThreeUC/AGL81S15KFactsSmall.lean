module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15KFactsSmall
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K21dRedProof
open KFactsSmall
open scoped Pointwise commutatorElement

public theorem isClassicalTwoOrG2_of_isK21dGroup {S : Type} [Group S] (h : IsK21dGroup S) :
    CFSG.AGLEmbedding.IsClassicalTwoOrG2 S := by
  rcases h with ⟨d, Q, hcase, he⟩ | h5 | hU | ⟨n, hn, he⟩
  · rcases hcase with ⟨hQ, hd4⟩ | ⟨hc4, hd⟩
    · refine Or.inl ⟨d, ?_, he⟩
      rcases hd4 with hd | hd | hd | hd <;> (rw [hd]; exact hQ)
    · refine Or.inl ⟨d, ?_, he⟩
      rw [hd]
      exact primePower_p_eq_two_of_card (Or.inr rfl) hc4
  · obtain ⟨d, ⟨q, hq, hd⟩, e⟩ := h5
    refine Or.inl ⟨d, ?_, e⟩
    rw [hd]
    exact primePower_p_eq_two_of_card (Or.inl rfl) hq
  · obtain ⟨d, ⟨q, hq, hd⟩, e⟩ := hU
    exact Or.inr (Or.inr ⟨d, Or.inr ⟨q, hq, hd⟩, e⟩)
  · rcases hn with rfl | rfl
    · exact Or.inr (Or.inl ⟨6, Or.inr (Or.inl rfl), he⟩)
    · exact Or.inr (Or.inl ⟨8, Or.inr (Or.inr rfl), he⟩)

end CFSG.LocalAnalysis.RankThreeUC.S15.K21dRedProof
