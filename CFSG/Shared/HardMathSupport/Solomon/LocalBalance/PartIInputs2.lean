module

public import CFSG.HardMathSupport.Solomon.LocalBalance.PartIInputs2
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.HardMathSupport.Solomon.LocalBalance

public theorem IsSUThreeTwoPow.isSUThreeExc {X : Type*} [Group X] (h : IsSUThreeTwoPow X) :
    IsSUThreeExc X := by
  obtain ⟨K, _, _, n, h2, -, h3, hK, ⟨e⟩⟩ := h
  refine ⟨K, inferInstance, inferInstance, 2 ^ n, hK, ?_, ⟨e⟩⟩
  exact two_pow_mod_nine_of_odd h2 h3

end CFSG.HardMathSupport.Solomon.LocalBalance
