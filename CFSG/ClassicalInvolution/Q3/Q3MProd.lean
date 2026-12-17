module

public import CFSG.ThirdParty.QiuzhenCFSG.Glauberman.Theorem5_1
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
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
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
import CFSG.Mathlib.Algebra.Group.Int.Units
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Shared.Mathlib.GroupTheory.Index
import CFSG.Shared.Mathlib.GroupTheory.Index_4

public section

namespace CFSG.ClassicalInvolution.Q3.M

variable {C : Type*} [Group C] [Finite C]

theorem card_sylow_inf_normal (P : Sylow 3 C) (N : Subgroup C) [N.Normal] :
    Nat.card ↥((P : Subgroup C) ⊓ N) = 3 ^ (Nat.card N).factorization 3 ∧
      ¬ 3 ∣ ((P : Subgroup C) ⊓ N).relIndex N := by
  obtain ⟨Q, hQ⟩ := CFSG.Glauberman.sylow_inf_normal P (N := N)
  have hcard : Nat.card ↥(((P : Subgroup C) ⊓ N).subgroupOf N) =
      3 ^ (Nat.card N).factorization 3 := by
    rw [← hQ]
    exact Q.card_eq_multiplicity
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (inf_le_right : (P : Subgroup C) ⊓ N ≤ N)).toEquiv]
    exact hcard
  · have h := Q.not_dvd_index
    have hidx : Q.index = ((P : Subgroup C) ⊓ N).relIndex N := by
      rw [Subgroup.relIndex, ← hQ]
    rwa [hidx] at h

theorem exists_sylow_sup_inf {U V : Subgroup C} [U.Normal] [V.Normal]
    (hcomm : ∀ u ∈ U, ∀ v ∈ V, u * v = v * u)
    (h2 : ∀ x ∈ U ⊓ V, ∃ k : ℕ, x ^ (2 ^ k) = 1)
    (h3 : ∀ x : C, (∃ k : ℕ, x ^ (3 ^ k) = 1) → ∃ u ∈ U, ∃ v ∈ V, x = u * v)
    (P P' : Sylow 3 C) :
    ∃ Q : Sylow 3 C, (Q : Subgroup C) = ((P : Subgroup C) ⊓ U) ⊔ ((P' : Subgroup C) ⊓ V) := by
  set A : Subgroup C := (P : Subgroup C) ⊓ U with hA
  set B : Subgroup C := (P' : Subgroup C) ⊓ V with hB
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x := fun x hx y hy => hcomm x hx.2 y hy.2
  have hAB1 : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨k, hk⟩ := h2 x ⟨hx.1.2, hx.2.2⟩
    obtain ⟨j, hj⟩ := P.isPGroup ⟨x, hx.1.1⟩
    exact (Subgroup.mem_bot.mpr (Quasithin.He9.WrH.eq_one_of_pow_two_three hk
      (by simpa using congrArg Subtype.val hj)))
  have hcardAB : Nat.card ↥(A ⊔ B) = Nat.card ↥A * Nat.card ↥B := by
    have := card_sup_mul_card_inf_of_comm hAB
    rwa [hAB1, Subgroup.card_bot, mul_one] at this
  obtain ⟨hAc, hAi⟩ := card_sylow_inf_normal P U
  obtain ⟨hBc, hBi⟩ := card_sylow_inf_normal P' V
  have hPle : (P : Subgroup C) ≤ U ⊔ V := by
    intro x hx
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := h3 x ⟨k, by simpa using congrArg Subtype.val hk⟩
    exact Subgroup.mul_mem_sup hu hv
  have hdvd1 : Nat.card ↥(P : Subgroup C) ∣ Nat.card ↥(U ⊔ V) := Subgroup.card_dvd_of_le hPle
  have hUV : Nat.card ↥(U ⊔ V) ∣ Nat.card ↥U * Nat.card ↥V :=
    Dvd.intro _ (card_sup_mul_card_inf_of_comm hcomm)
  have hU' := ComponentClassification.AutL2Facts.card_mul_relIndex (inf_le_right : (P : Subgroup C) ⊓ U ≤ U)
  have hV' := ComponentClassification.AutL2Facts.card_mul_relIndex (inf_le_right : (P' : Subgroup C) ⊓ V ≤ V)
  have hPcard : Nat.card ↥(P : Subgroup C) = 3 ^ (Nat.card C).factorization 3 :=
    P.card_eq_multiplicity
  have hcop : Nat.Coprime (Nat.card ↥(P : Subgroup C))
      (((P : Subgroup C) ⊓ U).relIndex U * ((P' : Subgroup C) ⊓ V).relIndex V) := by
    rw [hPcard]
    refine Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ?_ ?_)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hAi
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hBi
  have hdvd2 : Nat.card ↥(P : Subgroup C) ∣ Nat.card ↥A * Nat.card ↥B := by
    have h := hdvd1.trans hUV
    rw [← hU', ← hV'] at h
    have h' : Nat.card ↥(P : Subgroup C) ∣
        (Nat.card ↥A * Nat.card ↥B) *
          (((P : Subgroup C) ⊓ U).relIndex U * ((P' : Subgroup C) ⊓ V).relIndex V) := by
      convert h using 1
      ring
    exact hcop.dvd_of_dvd_mul_right h'
  have hpos : 0 < Nat.card ↥A * Nat.card ↥B := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hle1 : Nat.card ↥(P : Subgroup C) ≤ Nat.card ↥(A ⊔ B) := by
    rw [hcardAB]
    exact Nat.le_of_dvd hpos hdvd2
  have hpg : IsPGroup 3 ↥(A ⊔ B) :=
    IsPGroup.of_card (n := (Nat.card U).factorization 3 + (Nat.card V).factorization 3) (by
      rw [hcardAB, hAc, hBc, pow_add])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  refine ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ ?_).symm⟩
  have hQc : Nat.card ↥(Q : Subgroup C) = Nat.card ↥(P : Subgroup C) := by
    rw [Q.card_eq_multiplicity, hPcard]
  rw [hQc]
  exact hle1

end CFSG.ClassicalInvolution.Q3.M
