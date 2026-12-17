module

public import CFSG.Open.Defs
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Open.Defs_5

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

open scoped commutatorElement

theorem commutator_eq_of_isQuasisimple_of_not_le {G : Type*} [Group G] {L A : Subgroup G}
    (hq : CFSG.Open.IsQuasisimple ↥L) (hAN : A ≤ Subgroup.normalizer (L : Set G))
    (hnot : ¬ A ≤ L ⊔ Subgroup.centralizer (L : Set G)) : ⁅L, A⁆ = L := by
  have hnc : ¬ A ≤ Subgroup.centralizer (L : Set G) := fun h => hnot (h.trans le_sup_right)
  have h := GLTheoremB.commutator_eq_of_isQuasisimple hq hAN hnc
  rwa [Subgroup.commutator_comm] at h

end CFSG.LocalAnalysis.RankThreeUC.S15

end
