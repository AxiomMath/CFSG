module

public import CFSG.RankThree.PartOne.KC.OrthogonalReciprocal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431.OrthL2
open Polynomial
open CFSG.RankThree.PartOne.KCOrthogonal
variable {K : Type} [Field K]

public theorem reciprocalPolynomial_cyclotomic_three :
    reciprocalPolynomial (X ^ 2 + X + 1 : K[X]) = X ^ 2 + X + 1 := by
  have hdeg : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by compute_degree!
  have hc : (X ^ 2 + X + 1 : K[X]).coeff 0 = 1 := by simp
  unfold reciprocalPolynomial Polynomial.reverse
  rw [hdeg, hc]
  have h1 : (reflect 2 X : K[X]) = X := by
    have := reflect_monomial (R := K) 2 1
    simpa [revAt_le] using this
  simp [reflect_add, h1]
  ring

end CFSG.HardMathSupport.Dickson.Sec6.I1431.OrthL2
