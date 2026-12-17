module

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
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import CFSG.Mathlib.Data.Matrix.Mul

public section

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7

open Matrix

variable {F : Type*} [Field F]

theorem mul_eq_mul_of_minors {xi xj xk yi yj yk wi wj wk : F} (hk : wk ≠ 0)
    (hxi : xi * wk = xk * wi) (hxj : xj * wk = xk * wj) (hyi : yi * wk = yk * wi)
    (hyj : yj * wk = yk * wj) : xi * yj = xj * yi := by
  refine mul_left_cancel₀ (pow_ne_zero 2 hk) ?_
  linear_combination (yj * wk) * hxi + (xk * wi) * hyj - (yi * wk) * hxj - (xk * wj) * hyi

theorem sl2_commute_of_commute {x y y' : SpecialLinearGroup (Fin 2) F} (hx : x * x ≠ 1)
    (hy : y * x = x * y) (hy' : y' * x = x * y') : y * y' = y' * y := by
  have hA : ¬ ((x : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (x : Matrix (Fin 2) (Fin 2) F) 0 0 = (x : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    rintro ⟨h01, h10, h00⟩
    apply hx
    have hdet := x.2
    rw [det_fin_two, h01, h10, ← h00] at hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← h00] <;>
      linear_combination hdet
  have hy₀ : (y : Matrix (Fin 2) (Fin 2) F) * x = x * y := by
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) hy
    simpa using this
  have hy₀' : (y' : Matrix (Fin 2) (Fin 2) F) * x = x * y' := by
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) hy'
    simpa using this
  exact Subtype.ext (mul_comm_of_mul_eq_mul hA hy₀ hy₀')

end CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7
