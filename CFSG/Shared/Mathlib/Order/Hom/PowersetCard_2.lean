module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.Order.Hom.PowersetCard

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Model1520Aux
variable {K : Type} [Field K] [Finite K]

public theorem ringChar_ne_two_of_card_eq_three (hK3 : Nat.card K = 3) : ringChar K ≠ 2 := by
  intro h
  have h3 : ((2 : ℕ) : K) = 0 := (ringChar.spec K 2).mpr (by rw [h])
  exact two_ne_zero_of_card_eq_three hK3 (by simpa using h3)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Model1520Aux

namespace CFSG.EvenSmallLie.Child3.SelOmega
variable {K : Type*} [Field K]

public theorem units_eq_one_of_card_eq_two (hK : Nat.card K = 2) (c : Kˣ) : c = 1 := by
  rcases eq_zero_or_eq_one_of_card_eq_two hK (c : K) with h | h
  · exact absurd h c.ne_zero
  · exact Units.ext h

end CFSG.EvenSmallLie.Child3.SelOmega

namespace CFSG.LieType.SeitzGeneration.SpPlaneThreeF2
variable {K : Type} [Field K]

public theorem one_add_one_of_card_two (hK : Nat.card K = 2) : (1 : K) + 1 = 0 := by
  by_contra h
  have h1 := eq_one_of_card_two hK h
  exact one_ne_zero (by linear_combination h1 : (1 : K) = 0)

end CFSG.LieType.SeitzGeneration.SpPlaneThreeF2

namespace CFSG.EvenSmallLie.Child3.SelOmega
variable {K : Type*} [Field K]

public theorem charP_two_of_card_eq_two (hK : Nat.card K = 2) : CharP K 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_
  rcases eq_zero_or_eq_one_of_card_eq_two hK (2 : K) with h | h
  · exact h
  · exact absurd (by linear_combination h) (one_ne_zero (α := K))

end CFSG.EvenSmallLie.Child3.SelOmega
