module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.IsCyclicOfPRankLeOne
import CFSG.GroupTheory.PRankLeOneOfIsCyclic
import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem r873cen_pRank_quotient_center_le_one {K : Type} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (Z : Subgroup K) [Z.Normal]
    (h1 : CFSG.Open.pRank p (⊤ : Subgroup K) ≤ 1) :
    CFSG.Open.pRank p (⊤ : Subgroup (K ⧸ Z)) ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ : Nonempty (Sylow p K) := inferInstance
  have hS1 : CFSG.Open.pRank p (S : Subgroup K) ≤ 1 := by
    rw [(CFSG.SectionRank.pRank_sylow S).1]
    exact h1
  have hScyc : IsCyclic ↥(S : Subgroup K) := by
    refine CFSG.isCyclic_of_pRank_le_one hp hp2 S.isPGroup ?_
    rw [← CFSG.SectionRank.pRank_eq_pRank_top_subgroup (S : Subgroup K)]
    exact hS1
  have : IsCyclic ↥(S : Subgroup K) := hScyc
  have hTcyc : IsCyclic ↥((S : Subgroup K).map (QuotientGroup.mk' Z)) :=
    isCyclic_of_surjective ((QuotientGroup.mk' Z).subgroupMap (S : Subgroup K))
      ((QuotientGroup.mk' Z).subgroupMap_surjective (S : Subgroup K))
  let T : Sylow p (K ⧸ Z) := S.mapSurjective (QuotientGroup.mk'_surjective Z)
  have hT1 : CFSG.Open.pRank p (T : Subgroup (K ⧸ Z)) ≤ 1 := by
    rw [CFSG.SectionRank.pRank_eq_pRank_top_subgroup (T : Subgroup (K ⧸ Z))]
    exact CFSG.pRank_le_one_of_isCyclic hp hTcyc
  rw [← (CFSG.SectionRank.pRank_sylow T).1]
  exact hT1

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
