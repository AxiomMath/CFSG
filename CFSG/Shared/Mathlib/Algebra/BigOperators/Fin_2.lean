module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.End
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

namespace CFSG.RankThree.PartTwo.Sec21.Item21Early3Proof
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
public theorem ne_zero_of_pow_three {β : K} (h3 : β ^ 3 = 1) : β ≠ 0 := by
  rintro rfl
  norm_num at h3

end CFSG.RankThree.PartTwo.Sec21.Item21Early3Proof

namespace CFSG.RankThree.PartTwo.Sec21.Item21Early3Proof
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
public theorem sq_add_add_one_eq_zero {β : K} (h3 : β ^ 3 = 1) (h1 : β ≠ 1) : β ^ 2 + β + 1 = 0 := by
  have h : (β - 1) * (β ^ 2 + β + 1) = 0 := by
    have : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
    rw [this, h3, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

end CFSG.RankThree.PartTwo.Sec21.Item21Early3Proof
