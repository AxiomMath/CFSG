module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

namespace CFSG.ClassicalInvolution.Balance.Bootstrap
open scoped commutatorElement MatrixGroups
variable {G : Type*} [Group G]

public theorem commutatorElement_mul_mul_of_commute {A B : Subgroup G}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {a₁ a₂ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) {b₁ b₂ : G}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) : ⁅a₁ * b₁, a₂ * b₂⁆ = ⁅a₁, a₂⁆ * ⁅b₁, b₂⁆ := by
  have comm : ∀ (m : A) (n : B), Commute (A.subtype m) (B.subtype n) := fun m n =>
    hAB m m.2 n n.2
  set φ := MonoidHom.noncommCoprod A.subtype B.subtype comm with hφ
  have h := map_commutatorElement φ (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
  have e : (⁅((⟨a₁, ha₁⟩ : A), (⟨b₁, hb₁⟩ : B)), ((⟨a₂, ha₂⟩ : A), (⟨b₂, hb₂⟩ : B))⁆ : A × B) =
      (⁅(⟨a₁, ha₁⟩ : A), ⟨a₂, ha₂⟩⁆, ⁅(⟨b₁, hb₁⟩ : B), ⟨b₂, hb₂⟩⁆) := by
    ext <;> simp [commutatorElement_def]
  rw [e] at h
  simpa [hφ, commutatorElement_def] using h.symm

end CFSG.ClassicalInvolution.Balance.Bootstrap
