module

public import Mathlib.GroupTheory.Solvable

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

namespace CFSG.FeitThompson

variable {G : Type*} [Group G]

theorem derivedSeries_one_eq_bot [IsMulCommutative G] : Subgroup.derivedSeries G 1 = ⊥ := by
  rw [Subgroup.derivedSeries_one, commutator_eq_bot]

end CFSG.FeitThompson
