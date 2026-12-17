module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBGeneralLinearSmall

namespace CFSG.ComponentClassification.CatalogueBOrthogonalFourSplitComponents
universe u
variable {K : Type u} [Field K] [Finite K]

public theorem specialLinearTwo_three_solvable (hcard : Nat.card K = 3) :
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) K) := by
  let : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) K) :=
    CatalogueBGeneralLinear.generalLinear_two_small_solvable K (Or.inr hcard)
  exact Group.isSolvable_of_isSolvable_injective
    Matrix.SpecialLinearGroup.toGL_injective

end CFSG.ComponentClassification.CatalogueBOrthogonalFourSplitComponents
