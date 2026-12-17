module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

namespace Data

variable {G : Type} [Group G] [Finite G]

theorem k_eq_two_iff (D : Data G) :
    D.k = 2 ↔ ¬ CFSG.RankThree.PartOne.IsStronglyPEmbedded 3 D.M := by
  unfold Data.k CFSG.LocalAnalysis.RankThreeUC.kParam
  by_cases h : CFSG.RankThree.PartOne.IsStronglyPEmbedded 3 D.M <;> simp [h]

end Data

end CFSG.LocalAnalysis.UniquenessCase.UC22

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem isStronglyPEmbedded_of_k_eq_one (D : Data G) (hk : D.k = 1) :
    CFSG.RankThree.PartOne.IsStronglyPEmbedded 3 D.M := by
  by_contra hns
  have h2 : D.k = 2 := D.k_eq_two_iff.2 hns
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
