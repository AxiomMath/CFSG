module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Basic245
public import CFSG.LocalAnalysis.QuasithinUnique.GammaFamilies
import CFSG.Shared.LocalAnalysis.QuasithinUnique.GammaFamilies

public section

namespace CFSG.QuasithinUnique

open CFSG.Open

variable {G : Type} [Group G] [Finite G] {T M H S L : Subgroup G}

theorem lemma244 : Lemma244 := by
  intro G _ _ T M H S L hcs S₀ hS₀ hS₀S hHN
  have hSyl := hcs.isSylowTwoOf_normalizer hS₀ hS₀S hHN
  exact hSyl.eq_of_le (le_inf hcs.le_T hSyl.le) inf_le_right
    (hcs.setting.isPGroup.to_le inf_le_left)

end CFSG.QuasithinUnique
