module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalFourSplitAction
import CFSG.Mathlib.Algebra.CharP.Invertible

namespace CFSG.RankThree.PartOne
open CFSG.ComponentClassification.CatalogueBOrthogonalFourSplit
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem specialRho_injective [CharP K 2] : Function.Injective (specialRho (K := K)) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨c, hc2, h1, h2⟩ := (specialRho_eq_one_iff z).mp hz
  have hc : c = 1 := units_eq_one_of_sq_eq_one hc2
  subst hc
  rw [map_one] at h1 h2
  exact Prod.ext (Matrix.SpecialLinearGroup.toGL_injective (by rw [h1]; simp))
    (Matrix.SpecialLinearGroup.toGL_injective (by rw [h2]; simp))

end CFSG.RankThree.PartOne
