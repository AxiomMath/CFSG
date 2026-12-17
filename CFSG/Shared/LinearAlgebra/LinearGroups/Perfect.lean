module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.LinearAlgebra.LinearGroups.Perfect
import CFSG.Mathlib.Combinatorics.Additive.FreimanHom

namespace CFSG.Quasithin.A313
open Matrix

public theorem isPerfect_sl2 {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    Group.IsPerfect (SpecialLinearGroup (Fin 2) (ZMod r)) := by
  have := Fact.mk hr
  exact CFSG.LinearGroups.special_linear_dimension_two_perfect (exists_finset_card_four h5)

end CFSG.Quasithin.A313
