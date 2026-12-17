module


public import CFSG.LocalAnalysis.RankThreeUC.SourceSetting.AschbacherCommon

public section

namespace CFSG.LocalAnalysis.RankThreeUC

namespace SourceSetting

namespace TwoGroupNormalizerMaxLocal

open CFSG.Open Subgroup

variable {G : Type} [Group G] [Finite G]

theorem normalizer_le_of_maxTwoLocalsContaining_eq_singleton
    {W J M : Subgroup G} (hW : W ≠ ⊥) (hW2 : IsPGroup 2 W)
    (hJ : J ≤ normalizer (W : Set G))
    (h : maxTwoLocalsContaining J = {M}) :
    normalizer (W : Set G) ≤ M := by
  obtain ⟨H, hH, hNH⟩ := Section12.NonTI.exists_max_above
    (H0 := normalizer (W : Set G)) ⟨W, hW, hW2, rfl⟩
  have : H ∈ maxTwoLocalsContaining J := ⟨hH, hJ.trans hNH⟩
  rw [h] at this
  exact (this ▸ hNH)

end TwoGroupNormalizerMaxLocal

end SourceSetting

end CFSG.LocalAnalysis.RankThreeUC
