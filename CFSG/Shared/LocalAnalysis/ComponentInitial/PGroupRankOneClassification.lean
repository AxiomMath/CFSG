module

public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.ComponentInitial.PGroupRankOneClassification
import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank

namespace CFSG.RankThree.OddKernel
open Subgroup
open CFSG.SectionRank

public theorem pRank_le_one_of_surjective {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {M L : Type*} [Group M]
    [Group L] [Finite M] [Finite L] (ψ : M →* L) (hψ : Function.Surjective ψ)
    (hM : pRank p M ≤ 1) : pRank p L ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p M) := inferInstance
  have hP₀ : pRank p (P₀ : Subgroup M) ≤ 1 := (pRank_sylow P₀).2 ▸ hM
  have hcyc : IsCyclic (P₀ : Subgroup M) :=
    ((CFSG.LocalAnalysis.ComponentInitial.pgroup_rank_one_classification hp P₀.isPGroup).1
      hP₀).resolve_right fun h => hp2 h.1
  have hQ : IsCyclic ((P₀.mapSurjective hψ : Sylow p L) : Subgroup L) := by
    rw [Sylow.coe_mapSurjective]
    exact isCyclic_of_surjective (ψ.subgroupMap _) (ψ.subgroupMap_surjective _)
  rw [← (pRank_sylow (P₀.mapSurjective hψ)).2]
  exact (CFSG.LocalAnalysis.ComponentInitial.pgroup_rank_one_classification hp
    (P₀.mapSurjective hψ).isPGroup).2 (Or.inl hQ)

end CFSG.RankThree.OddKernel
