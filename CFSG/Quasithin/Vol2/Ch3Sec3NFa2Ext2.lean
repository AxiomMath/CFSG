module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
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
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin.H13.NFa2

open scoped Pointwise

variable {G : Type} [Group G]

theorem isPGroup_two_of_le_sup [Finite G] {L T C : Subgroup G} (hT : IsPGroup 2 T)
    (hTL : T ≤ Subgroup.normalizer (L : Set G)) (hC : C ≤ L ⊔ T)
    (hCL : IsPGroup 2 ↥(C ⊓ L)) : IsPGroup 2 ↥C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.iff_orderOf.mpr fun x => ?_
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos (x : G)).ne'
  have hxo : orderOf (x : G) = orderOf x := Subgroup.orderOf_coe x
  set y : G := (x : G) ^ (2 ^ a) with hy
  have hdvd : 2 ^ a ∣ orderOf (x : G) := by rw [hab]; exact dvd_mul_right _ _
  have hyo : orderOf y = b := by
    rw [hy, orderOf_pow_of_dvd (pow_ne_zero _ (by norm_num)) hdvd, hab]
    exact Nat.mul_div_cancel_left b (by positivity)
  have hyC : y ∈ C := C.pow_mem x.2 _
  have hyL : y ∈ L := odd_mem_of_sup hT hTL (hC hyC) (hyo ▸ hb)
  obtain ⟨c, hc⟩ := (IsPGroup.iff_orderOf.mp hCL) ⟨y, Subgroup.mem_inf.mpr ⟨hyC, hyL⟩⟩
  rw [Subgroup.orderOf_mk, hyo] at hc
  have hb1 : b = 1 := by
    rcases c with _ | c
    · simpa using hc
    · exfalso
      have : Odd (2 ^ (c + 1)) := hc ▸ hb
      exact (Nat.not_even_iff_odd.mpr this) (by simp [pow_succ])
  exact ⟨a, by rw [← hxo, hab, hb1, mul_one]⟩

end CFSG.Quasithin.H13.NFa2
