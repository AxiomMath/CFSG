module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15RowStmts
import CFSG.RankThree.PartOne.N143.Inspect613Even
import CFSG.LargeExtraspecial.DW2AOut
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import CFSG.Shared.Adapters.LinearCatalogStated

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

@[expose] def KOutLin : Prop :=
  ∀ (S : Type) [Group S] [Finite S], (IsLinTwo 6 S ∨ IsLinTwo 7 S) → ∀ φ : MulAut S,
    ∃ k : ℕ, φ ^ (2 ^ k) ∈ (MulAut.conj : S →* MulAut S).range

theorem KOutLin_holds : KOutLin := by
  intro S _ _ hS φ
  refine kout_of_isPGroup ?_ φ
  rcases hS with ⟨Q, hQ2, hQc, d, hd, ⟨e⟩⟩ | ⟨Q, hQ2, hQc, d, hd, ⟨e⟩⟩
  · obtain ⟨d1, hv⟩ := d
    simp only at hd
    subst hd
    have hm := HardMathSupport.Cooperstein.Coordinator.statedClassicalModel_PSL_of_lieA hv e
    obtain ⟨hp, he⟩ := primePower_card_two hQc
    rw [hp, he] at hm
    have h : CFSG.Blueprint.LieModel S .PSL (5 + 1) 2 1 := Or.inl ⟨by decide, hm⟩
    exact CFSG.LargeExtraspecial.DW.isPGroup_outer_psl (by norm_num) h
  · obtain ⟨d1, hv⟩ := d
    simp only at hd
    subst hd
    have hm := HardMathSupport.Cooperstein.Coordinator.statedClassicalModel_PSL_of_lieA hv e
    obtain ⟨hp, he⟩ := primePower_card_two hQc
    rw [hp, he] at hm
    have h : CFSG.Blueprint.LieModel S .PSL (6 + 1) 2 1 := Or.inl ⟨by decide, hm⟩
    exact CFSG.LargeExtraspecial.DW.isPGroup_outer_psl (by norm_num) h

end CFSG.LocalAnalysis.RankThreeUC.S15
