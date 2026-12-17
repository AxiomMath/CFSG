module

public import Mathlib.Algebra.Polynomial.Reverse
import CFSG.Mathlib.Algebra.Polynomial.Degree.TrailingDegree

namespace CFSG.RankThree.PartOne.KCOrthogonal
open Polynomial
variable {K : Type*} [Field K]

public theorem natDegree_reverse_of_coeff_zero_ne {p : K[X]} (h0 : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero_of_coeff_zero_ne h0, Nat.sub_zero]

end CFSG.RankThree.PartOne.KCOrthogonal
