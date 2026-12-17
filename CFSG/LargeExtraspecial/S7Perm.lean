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
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.LargeExtraspecial.S7

open Equiv

theorem perm_three_exists_conj (f : Perm (Fin 3) →* Perm (Fin 3)) (hf : Function.Injective f) :
    ∃ τ : Perm (Fin 3), ∀ σ, f σ = τ * σ * τ⁻¹ := by
  have key : ∀ a b : Perm (Fin 3), (a * a = 1 ∧ a ≠ 1 ∧ b * b = 1 ∧ b ≠ 1 ∧ a ≠ b) →
      ∃ τ : Perm (Fin 3), a = τ * swap 0 1 * τ⁻¹ ∧ b = τ * swap 1 2 * τ⁻¹ := by
    decide
  obtain ⟨τ, ha, hb⟩ := key (f (swap 0 1)) (f (swap 1 2))
    ⟨by rw [← map_mul, swap_mul_self, map_one], (map_ne_one_iff f hf).mpr (by decide),
      by rw [← map_mul, swap_mul_self, map_one], (map_ne_one_iff f hf).mpr (by decide),
      hf.ne (by decide)⟩
  refine ⟨τ, fun σ => ?_⟩
  rcases perm_words σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact ha
  · exact hb
  · rw [map_mul, ha, hb]
    group
  · rw [map_mul, ha, hb]
    group
  · rw [map_mul, map_mul, ha, hb]
    group

theorem nonempty_mulEquiv_perm_three {X : Type*} [Group X] [Finite X] (hX : Nat.card X = 6)
    {T : Subgroup X} (hT : Nat.card T = 2) (hTn : ¬ T.Normal) :
    Nonempty (X ≃* Perm (Fin 3)) := by
  have hcore : T.normalCore = ⊥ := by
    have hdvd : Nat.card T.normalCore ∣ 2 := hT ▸ Subgroup.card_dvd_of_le (Subgroup.normalCore_le T)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · exfalso
      apply hTn
      have heq : T.normalCore = T :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.normalCore_le T) (by rw [h, hT])
      rw [← heq]
      exact Subgroup.normalCore_normal T
  have hindex : T.index = 3 := by
    have h := Subgroup.card_mul_index T
    rw [hT, hX] at h
    omega
  have hcardQ : Nat.card (X ⧸ T) = 3 := by
    rw [← Subgroup.index_eq_card, hindex]
  have hinj : Function.Injective (MulAction.toPermHom X (X ⧸ T)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore]
  have hbij : Function.Bijective (MulAction.toPermHom X (X ⧸ T)) :=
    hinj.bijective_of_nat_card_le (by rw [Nat.card_perm, hcardQ, hX]; decide)
  exact ⟨(MulEquiv.ofBijective _ hbij).trans
    (Equiv.permCongrHom (Finite.equivFinOfCardEq hcardQ))⟩

end CFSG.LargeExtraspecial.S7
