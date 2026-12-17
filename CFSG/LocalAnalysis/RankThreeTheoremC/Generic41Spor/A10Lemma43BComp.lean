module

public import CFSG.Open.Defs
import CFSG.GroupTheory.LocalCores.Components
import CFSG.GroupTheory.Fitting.CharacteristicP
import CFSG.Shared.LocalAnalysis.ComponentClassification.LocalComponents

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.A10B123

open CFSG.Open Subgroup

variable {Y : Type} [Group Y] [Finite Y]

theorem mem_normalizer_of_comp {K J : Subgroup Y} (hK : IsComponentOf K ⊤) (hJ : IsComponentOf J ⊤)
    {a : Y} (ha : a ∈ K) : a ∈ normalizer (J : Set Y) := by
  by_cases hKJ : K = J
  · subst hKJ
    exact Subgroup.le_normalizer ha
  · exact Subgroup.centralizer_le_normalizer (J : Set Y)
      (Subgroup.mem_centralizer_iff.mpr fun h hh => (commute_of_isComponentOf_ne hK hJ hKJ a ha h hh).symm)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.A10B123
