module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.GroupTheory.OrderBelowSixtySolvable
import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix

namespace CFSG.ClassicalInvolution.Upgrade
open scoped MatrixGroups

public theorem isSolvable_sl_two_of_card_lt {F : Type} [Field F] [Finite F] (hF : Nat.card F < 4) :
    Group.IsSolvable SL(2, F) := by
  refine CFSG.GroupTheory.groups_order_below_sixty_solvable ?_
  rw [CFSG.SL2MinimalFaithful.card_specialLinearGroup_fin_two]
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  interval_cases (Nat.card F) <;> norm_num

end CFSG.ClassicalInvolution.Upgrade
