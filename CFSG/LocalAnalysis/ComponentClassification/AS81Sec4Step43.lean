module

public import CFSG.LocalAnalysis.ComponentClassification.AS81Sec4S1
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.ComponentClassification.AS81

open Subgroup CFSG.ABGLocalTools HeSylow

variable {G : Type} [Group G] [Finite G]

theorem step43_of
    (h44 : Step44ii) : Step43 := by
  intro G _ _ A R g E F hset S₁ hSN
  obtain ⟨Q, E', F', U, z, k, -, hm⟩ := exists_sylModel_of_step44 h44 hset hSN
  exact Asc75T4.isSylowOf_top_of_normalizer_le hSN (normalizer_le_of_sylModel hset hSN hm)

end CFSG.ComponentClassification.AS81
