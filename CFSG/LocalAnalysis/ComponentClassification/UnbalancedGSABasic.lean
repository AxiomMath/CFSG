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
public import Mathlib.RingTheory.WittVector.IsPoly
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
import CFSG.Mathlib.Algebra.Group.Subgroup.Even

public noncomputable section

namespace CFSG.ComponentClassification.UnbalancedGS.AHelpers

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem mem_sup_zpowers_iff {B : Subgroup G} {g : G} (hgN : g ∈ normalizer (B : Set G))
    (hg : g ∉ B) (hg2 : g ^ 2 ∈ B) (x : G) :
    x ∈ B ⊔ zpowers g ↔ x ∈ B ∨ ∃ b ∈ B, x = b * g := by
  have hle : zpowers g ≤ normalizer (B : Set G) := zpowers_le.mpr hgN
  constructor
  · intro hx
    have hx' : x ∈ ((B ⊔ zpowers g : Subgroup G) : Set G) := hx
    rw [coe_mul_of_right_le_normalizer_left B (zpowers g) hle] at hx'
    obtain ⟨b, hb, y, hy, rfl⟩ := hx'
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    rcases Int.even_or_odd k with hk | hk
    · left
      exact B.mul_mem hb ((zpow_mem_iff_even hg hg2 k).mpr hk)
    · right
      refine ⟨b * g ^ (k - 1), B.mul_mem hb ((zpow_mem_iff_even hg hg2 _).mpr ?_), ?_⟩
      · exact hk.sub_odd odd_one
      · rw [mul_assoc, ← zpow_add_one, sub_add_cancel]
  · rintro (hx | ⟨b, hb, rfl⟩)
    · exact Subgroup.mem_sup_left hx
    · exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right (mem_zpowers g))

theorem relIndex_sup_zpowers_eq_two {B : Subgroup G} {g : G} (hgN : g ∈ normalizer (B : Set G))
    (hg : g ∉ B) (hg2 : g ^ 2 ∈ B) : B.relIndex (B ⊔ zpowers g) = 2 := by
  rw [relIndex_eq_two_iff]
  refine ⟨g, Subgroup.mem_sup_right (mem_zpowers g), fun x hx => ?_⟩
  rcases (mem_sup_zpowers_iff hgN hg hg2 x).mp hx with hxB | ⟨b, hb, rfl⟩
  · refine Or.inr ⟨hxB, fun h => hg ?_⟩
    have : g = x⁻¹ * (x * g) := by group
    rw [this]
    exact B.mul_mem (B.inv_mem hxB) h
  · refine Or.inl ⟨?_, fun h => hg ?_⟩
    · rw [mul_assoc, ← sq]
      exact B.mul_mem hb hg2
    · have : g = b⁻¹ * (b * g) := by group
      rw [this]
      exact B.mul_mem (B.inv_mem hb) h

theorem card_sup_zpowers_eq_two_mul {B : Subgroup G} {g : G} (hgN : g ∈ normalizer (B : Set G))
    (hg : g ∉ B) (hg2 : g ^ 2 ∈ B) : Nat.card (B ⊔ zpowers g : Subgroup G) = 2 * Nat.card B := by
  have h := relIndex_mul_card B (B ⊔ zpowers g)
  rw [inf_eq_left.mpr le_sup_left, relIndex_sup_zpowers_eq_two hgN hg hg2] at h
  exact h.symm

end CFSG.ComponentClassification.UnbalancedGS.AHelpers
