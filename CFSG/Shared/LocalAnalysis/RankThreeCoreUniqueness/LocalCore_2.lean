module

public import CFSG.Open.Defs
import CFSG.LieType.BorelTits.Basic
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.LocalCore

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open

public theorem r873s52_pCoreOf_le_pCoreOf_of_isSubnormal {G : Type} [Group G] {A B : Subgroup G}
    (h : IsSubnormal A B) : pCoreOf 2 A ≤ pCoreOf 2 B := by
  induction h with
  | refl => exact le_rfl
  | @step H M K hle hN _ ih =>
    refine le_trans ?_ ih
    refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
      ((CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_le 2 H).trans hle) ?_
      (CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_isPGroup 2 H)
    intro m hm
    have hmH : m ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hN hm
    exact CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 H hmH

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
