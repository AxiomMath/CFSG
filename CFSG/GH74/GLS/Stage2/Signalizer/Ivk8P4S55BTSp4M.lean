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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import CFSG.Mathlib.Data.Matrix.Mul

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT

namespace BS4

open Matrix

variable {F : Type} [Field F]

theorem comm_of_comm_nonscalar {B M N : Matrix (Fin 2) (Fin 2) F} (hB : ∀ c : F, B ≠ c • 1)
    (hM : M * B = B * M) (hN : N * B = B * N) : M * N = N * M := by
  obtain ⟨x, y, rfl⟩ := exists_eq_smul_add_smul hB hM
  obtain ⟨x', y', rfl⟩ := exists_eq_smul_add_smul hB hN
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_add, smul_smul]
  rw [mul_comm x' x, mul_comm y' x, mul_comm x' y, mul_comm y' y]
  abel

theorem lr_mul {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} (hM : M.toBlocks₂₁ = 0) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  have h0 : ∀ l, M (Sum.inr i) (Sum.inl l) = 0 := fun l => congrFun (congrFun hM i) l
  simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem ll_mul {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} (hM : M.toBlocks₂₁ = 0)
    (hN : N.toBlocks₂₁ = 0) : (M * N).toBlocks₂₁ = 0 := by
  ext i j
  have h0 : ∀ l, M (Sum.inr i) (Sum.inl l) = 0 := fun l => congrFun (congrFun hM i) l
  have h1 : ∀ l, N (Sum.inr l) (Sum.inl j) = 0 := fun l => congrFun (congrFun hN l) j
  simp [Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type, h0, h1]

theorem ul_transpose_mul_lr {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} {μ : F}
    (hM : M.toBlocks₂₁ = 0) (hJ : Mᵀ * Matrix.fromBlocks 0 1 (-1) 0 * M =
      μ • Matrix.fromBlocks 0 1 (-1) 0) : M.toBlocks₁₁ᵀ * M.toBlocks₂₂ = μ • 1 := by
  ext i j
  have h := congrFun (congrFun hJ (Sum.inl i)) (Sum.inr j)
  have h0 : ∀ k l, M (Sum.inr k) (Sum.inl l) = 0 := fun k l => congrFun (congrFun hM k) l
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, h0] at h
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply] at h ⊢
  convert h using 1

end BS4

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT
