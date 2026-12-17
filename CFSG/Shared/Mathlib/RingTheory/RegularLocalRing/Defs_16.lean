module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG
variable {K : Type} [Field K]

public theorem eq_of_mul_self_eq [CharP K 2] {a b : K} (h : a * a = b * b) : a = b := by
  have h2 : (a - b) * (a - b) = 0 := by
    linear_combination h + (b * b - a * b) * (CharTwo.two_eq_zero : (2 : K) = 0)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h2)

end CFSG
