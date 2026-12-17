module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.GroupTheory.OrderBelowSixtySolvable
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16k_isSolvable_GL_of_card_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) (hι : Fintype.card ι ≤ 2) :
    Group.IsSolvable (GL ι K) := by
  have : Fintype K := Fintype.ofFinite K
  have hK' : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  exact CFSG.GroupTheory.groups_order_below_sixty_solvable (s16k_card_GL_le_six hK' hι)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
