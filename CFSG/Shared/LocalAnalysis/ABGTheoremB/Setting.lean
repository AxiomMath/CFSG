module

public import CFSG.LocalAnalysis.ABGTheoremB.Setting
import CFSG.CharacterTheory.Wreathed.InvertedOddCyclingLiftSupport

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G} [Finite G]

public theorem T_isKleinFour (hσ : σ.IsValid) : IsKleinFour σ.T := by
  apply CFSG.Wreathed.isKleinFour_closure_pair hσ.x_order hσ.x₂_order hσ.commute
  rw [Subgroup.disjoint_def]
  intro g hg hg'
  rcases eq_one_or_eq_of_mem_zpowers_two hσ.x_order hg with h | h
  · exact h
  rcases eq_one_or_eq_of_mem_zpowers_two hσ.x₂_order hg' with h' | h'
  · exact h'
  exact absurd (h.symm.trans h') hσ.x_ne_x₂

end CFSG.ABGTheoremB.TotallyInverted.Omnibus
