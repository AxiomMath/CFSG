module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
import CFSG.Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

public section

namespace CFSG.TwoRankLowerBound.Helpers

theorem two_quadratic_relations_force_values_eq_degrees {field : Type*} [Field field]
    (firstDegree secondDegree thirdDegree fourthDegree fifthDegree : field)
    (firstValue secondValue thirdValue fourthValue fifthValue : field)
    (hfirst : firstDegree ≠ 0) (hsecond : secondDegree ≠ 0) (hthird : thirdDegree ≠ 0)
    (hfourth : fourthDegree ≠ 0) (hfifth : fifthDegree ≠ 0)
    (hdegreefourth : fourthDegree = -secondDegree - thirdDegree)
    (hdegreefifth : fifthDegree = -firstDegree - thirdDegree)
    (hvaluefourth : fourthValue = secondValue + thirdValue)
    (hvaluefifth : fifthValue = firstValue + thirdValue)
    (hquadraticfourth : secondValue ^ 2 / secondDegree + thirdValue ^ 2 / thirdDegree +
      fourthValue ^ 2 / fourthDegree = 0)
    (hquadraticfifth : firstValue ^ 2 / firstDegree + thirdValue ^ 2 / thirdDegree +
      fifthValue ^ 2 / fifthDegree = 0)
    (hdegreesum : 1 + firstDegree + secondDegree + thirdDegree = 0)
    (hvaluesum : 1 + firstValue + secondValue + thirdValue = 0) :
    firstValue = firstDegree ∧ secondValue = secondDegree ∧ thirdValue = thirdDegree := by
  have hsecondratio := three_term_quadratic_ratio secondDegree thirdDegree fourthDegree
    secondValue thirdValue fourthValue hsecond hthird hfourth hdegreefourth hvaluefourth
    hquadraticfourth
  have hfirstratio := three_term_quadratic_ratio firstDegree thirdDegree fifthDegree
    firstValue thirdValue fifthValue hfirst hthird hfifth hdegreefifth hvaluefifth
    hquadraticfifth
  let ratio := thirdValue / thirdDegree
  have hfirstvalue : firstValue = ratio * firstDegree := by
    change firstValue = (thirdValue / thirdDegree) * firstDegree
    rw [← hfirstratio, div_mul_cancel₀ _ hfirst]
  have hsecondvalue : secondValue = ratio * secondDegree := by
    change secondValue = (thirdValue / thirdDegree) * secondDegree
    rw [← hsecondratio, div_mul_cancel₀ _ hsecond]
  have hthirdvalue : thirdValue = ratio * thirdDegree := by
    exact (div_mul_cancel₀ _ hthird).symm
  have hratioone : ratio = 1 := by
    rw [hfirstvalue, hsecondvalue, hthirdvalue] at hvaluesum
    linear_combination ratio * hdegreesum - hvaluesum
  simp only [hratioone, one_mul] at hfirstvalue hsecondvalue hthirdvalue
  exact ⟨hfirstvalue, hsecondvalue, hthirdvalue⟩

theorem three_character_quadratic_rigidity {field : Type*} [Field field]
    (leftDegree rightDegree leftValue rightValue : field)
    (hleft : leftDegree ≠ 0) (hright : rightDegree ≠ 0)
    (hdegrees : 1 + leftDegree + rightDegree = 0)
    (hvalues : 1 + leftValue + rightValue = 0)
    (hquadratic : 1 + leftValue ^ 2 / leftDegree + rightValue ^ 2 / rightDegree = 0) :
    leftValue = leftDegree ∧ rightValue = rightDegree := by
  have hrightdegree : rightDegree = -(1 : field) - leftDegree := by linear_combination hdegrees
  have hrightvalue : -rightValue = 1 + leftValue := by linear_combination -hvalues
  have hquadratic' : (1 : field) ^ 2 / 1 + leftValue ^ 2 / leftDegree +
      (-rightValue) ^ 2 / rightDegree = 0 := by simpa using hquadratic
  have hratio := three_term_quadratic_ratio (1 : field) leftDegree rightDegree 1 leftValue
    (-rightValue) one_ne_zero hleft hright hrightdegree hrightvalue hquadratic'
  have hleftvalue : leftValue = leftDegree := by
    have hratio' : leftValue / leftDegree = 1 := by simpa using hratio.symm
    exact (div_eq_one_iff_eq hleft).mp hratio'
  refine ⟨hleftvalue, ?_⟩
  rw [hleftvalue] at hvalues
  linear_combination hvalues - hdegrees

end CFSG.TwoRankLowerBound.Helpers
