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
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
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
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Lattice_2
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

namespace CFSG.ComponentClassification.M12Cover.CyclicKernel

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commute_of_mem_sup_of_commute {E A : Subgroup G} (hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (hc : ∀ x ∈ E, ∀ y ∈ A, x * y = y * x) {x m : G} (hx : x ∈ E) (hm : m ∈ E ⊔ A) :
    x * m = m * x := by
  obtain ⟨e, he, a, ha, rfl⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hc hm
  rw [← mul_assoc, hE x hx e he, mul_assoc, hc x hx a ha, ← mul_assoc]

theorem commutator_sup_eq_of_commute {E A : Subgroup G} (hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (hc : ∀ x ∈ E, ∀ y ∈ A, x * y = y * x) : ⁅E ⊔ A, E ⊔ A⁆ = ⁅A, A⁆ := by
  refine le_antisymm ?_ (commutator_mono le_sup_right le_sup_right)
  rw [commutator_le]
  intro x hx y hy
  obtain ⟨e₁, he₁, a₁, ha₁, rfl⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hc hx
  obtain ⟨e₂, he₂, a₂, ha₂, rfl⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hc hy
  have hm : a₁ * (e₂ * a₂) * a₁⁻¹ ∈ E ⊔ A :=
    mul_mem (mul_mem (mem_sup_right ha₁) hy) (inv_mem (mem_sup_right ha₁))
  have h1 : e₁ * (a₁ * (e₂ * a₂) * a₁⁻¹) * e₁⁻¹ = a₁ * (e₂ * a₂) * a₁⁻¹ := by
    rw [commute_of_mem_sup_of_commute hE hc he₁ hm, mul_inv_cancel_right]
  have hcA : ⁅a₁, a₂⁆ ∈ A := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha₁ ha₂) (inv_mem ha₁)) (inv_mem ha₂)
  have h2 : e₂ * ⁅a₁, a₂⁆ * e₂⁻¹ = ⁅a₁, a₂⁆ := by
    rw [hc e₂ he₂ _ hcA, mul_inv_cancel_right]
  have h3 : a₁ * e₂ = e₂ * a₁ := (hc e₂ he₂ a₁ ha₁).symm
  have key : ⁅e₁ * a₁, e₂ * a₂⁆ = ⁅a₁, a₂⁆ := by
    calc ⁅e₁ * a₁, e₂ * a₂⁆
        = e₁ * (a₁ * (e₂ * a₂) * a₁⁻¹) * e₁⁻¹ * (e₂ * a₂)⁻¹ := by
          rw [commutatorElement_def]; group
      _ = a₁ * e₂ * a₂ * a₁⁻¹ * (e₂ * a₂)⁻¹ := by rw [h1]; group
      _ = e₂ * ⁅a₁, a₂⁆ * e₂⁻¹ := by rw [h3, commutatorElement_def]; group
      _ = ⁅a₁, a₂⁆ := h2
  rw [key]
  exact commutator_mem_commutator ha₁ ha₂

theorem eq_one_or_eq_of_sq_eq_one_of_isCyclic [Finite G] {K : Subgroup G} (hK : IsCyclic K)
    {t x : G} (ht : t ∈ K) (ht2 : orderOf t = 2) (hx : x ∈ K) (hx2 : x ^ 2 = 1) :
    x = 1 ∨ x = t := by
  by_cases h1 : x = 1
  · exact Or.inl h1
  · exact Or.inr (LocalAnalysis.UniquenessCase.UC22.eq_of_orderOf_two_of_isCyclic hK hx ht (orderOf_eq_prime hx2 h1) ht2)

theorem exists_orderOf_eq_four_of_isCyclic [Finite G] {K : Subgroup G} (hK : IsCyclic K)
    (hK2 : IsPGroup 2 K) (hcard : 2 < Nat.card K) : ∃ a ∈ K, orderOf a = 4 := by
  have := hK
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK2
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  have h4 : 4 ∣ Nat.card K := by
    rw [hn]
    have h2n : 2 ≤ n := by
      by_contra h
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl <;> rw [hn] at hcard <;> norm_num at hcard
    exact (pow_dvd_pow 2 h2n : 2 ^ 2 ∣ 2 ^ n)
  refine ⟨((γ ^ (orderOf γ / 4) : K) : G), (γ ^ (orderOf γ / 4)).2, ?_⟩
  rw [Subgroup.orderOf_coe]
  exact orderOf_pow_orderOf_div (by rw [hγ]; exact Nat.card_pos.ne') (by rw [hγ]; exact h4)

theorem exists_pow_orderOf_eq_four [Finite G] {K : Subgroup G} (hK : IsCyclic K)
    (hK2 : IsPGroup 2 K) {t s : G} (ht : t ∈ K) (ht2 : orderOf t = 2) (hs : s ∈ K)
    (hs1 : s ≠ 1) (hst : s ≠ t) : ∃ n : ℕ, orderOf (s ^ n) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK2
  have hsd : orderOf s ∣ 2 ^ n := by rw [← hn]; exact Subgroup.orderOf_dvd_natCard K hs
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsd
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · exact hs1 (orderOf_eq_one_iff.mp (by rw [hm, pow_zero]))
    · exact hst (LocalAnalysis.UniquenessCase.UC22.eq_of_orderOf_two_of_isCyclic hK hs ht (by rw [hm, pow_one]) ht2)
  refine ⟨orderOf s / 4, orderOf_pow_orderOf_div (orderOf_pos s).ne' ?_⟩
  rw [hm]
  exact (pow_dvd_pow 2 hm2 : 2 ^ 2 ∣ 2 ^ m)

section LargeKernel

variable {T : Subgroup G} {t a : G}

theorem mem_centralizer_of_conj_mem
    (hsq : ∀ h ∈ centralizer {t}, ∀ s ∈ T, h ^ 2 * s = s * h ^ 2)
    (hobs : ∀ g : G, (∀ s ∈ T, g⁻¹ * s * g ∈ centralizer {t}) → g ∈ centralizer {t})
    (ha : a ^ 2 = t) {g : G} (hg : g * a * g⁻¹ ∈ centralizer {t}) : g ∈ centralizer {t} := by
  apply hobs
  intro s hs
  have h := hsq _ hg s hs
  rw [conj_pow, ha] at h
  rw [mem_centralizer_singleton_iff]
  calc g⁻¹ * s * g * t = g⁻¹ * (s * (g * t * g⁻¹)) * g := by group
    _ = g⁻¹ * (g * t * g⁻¹ * s) * g := by rw [h]
    _ = t * (g⁻¹ * s * g) := by group

theorem eq_of_isConj_of_commute
    (hsq : ∀ h ∈ centralizer {t}, ∀ s ∈ T, h ^ 2 * s = s * h ^ 2)
    (hobs : ∀ g : G, (∀ s ∈ T, g⁻¹ * s * g ∈ centralizer {t}) → g ∈ centralizer {t})
    (ha : a ^ 2 = t) {q : G} (hq : IsConj t q) (hqa : q * a = a * q) : q = t := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hq
  have hc : c⁻¹ * a * c⁻¹⁻¹ ∈ centralizer {t} := by
    rw [mem_centralizer_singleton_iff]
    calc c⁻¹ * a * c⁻¹⁻¹ * t = c⁻¹ * (a * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * (c * t * c⁻¹ * a) * c := by rw [hqa]
      _ = t * (c⁻¹ * a * c⁻¹⁻¹) := by group
  have hc' := inv_mem (mem_centralizer_of_conj_mem hsq hobs ha hc)
  rw [inv_inv, mem_centralizer_singleton_iff] at hc'
  rw [hc', mul_inv_cancel_right]

theorem conj_eq_inv_of_isConj [Finite G] (hTc : IsCyclic T) (ht : orderOf t = 2)
    (hsq : ∀ h ∈ centralizer {t}, ∀ s ∈ T, h ^ 2 * s = s * h ^ 2)
    (hobs : ∀ g : G, (∀ s ∈ T, g⁻¹ * s * g ∈ centralizer {t}) → g ∈ centralizer {t})
    (haT : a ∈ T) (ha : a ^ 2 = t) {q : G} (hqT : q * a * q⁻¹ ∈ T) (hq : IsConj t q)
    (hqt : q ≠ t) : q * a * q⁻¹ = a⁻¹ := by
  have ha4 := orderOf_eq_four_of_sq ha ht
  have hc4 : orderOf (q * a * q⁻¹) = 4 := by
    rw [show q * a * q⁻¹ = MulAut.conj q a from rfl, MulEquiv.orderOf_eq, ha4]
  rcases eq_or_inv_of_cyc hTc haT hqT ha4 hc4 with h | h
  · exact absurd (eq_of_isConj_of_commute hsq hobs ha hq (mul_inv_eq_iff_eq_mul.mp h)) hqt
  · exact h

theorem eq_one_or_eq_of_isConj_of_commute [Finite G] (hTc : IsCyclic T) (hT2 : IsPGroup 2 T)
    (htT : t ∈ T) (ht : orderOf t = 2)
    (hsq : ∀ h ∈ centralizer {t}, ∀ s ∈ T, h ^ 2 * s = s * h ^ 2)
    (hobs : ∀ g : G, (∀ s ∈ T, g⁻¹ * s * g ∈ centralizer {t}) → g ∈ centralizer {t})
    (haT : a ∈ T) (ha : a ^ 2 = t) {q : G} (hq : IsConj t q) (hqt : q ≠ t) {s : G}
    (hs : s ∈ T) (hqs : q * s = s * q) : s = 1 ∨ s = t := by
  by_contra hne
  push Not at hne
  obtain ⟨n, hn⟩ := exists_pow_orderOf_eq_four hTc hT2 htT ht hs hne.1 hne.2
  have hqn : q * s ^ n = s ^ n * q := ((Commute.pow_right hqs n : Commute q (s ^ n)))
  rcases eq_or_inv_of_cyc hTc haT (pow_mem hs n)
      (orderOf_eq_four_of_sq ha ht) hn with h | h
  · rw [h] at hqn
    exact hqt (eq_of_isConj_of_commute hsq hobs ha hq hqn)
  · rw [h] at hqn
    have hqa : q * a = a * q := by
      have := congrArg (fun x => x⁻¹) hqn
      simp only [mul_inv_rev, inv_inv] at this
      calc q * a = q * (a * q⁻¹) * q := by group
        _ = q * (q⁻¹ * a) * q := by rw [this]
        _ = a * q := by group
    exact hqt (eq_of_isConj_of_commute hsq hobs ha hq hqa)

end LargeKernel

theorem conj_eq_of_mem_normalizer_of_center_eq_zpowers {L : Subgroup G} {t : L}
    (hZ : center L = zpowers t) (ht : orderOf t = 2) {h : G}
    (hh : h ∈ normalizer (L : Set G)) : h * t * h⁻¹ = t := by
  have hmem : ∀ x, x ∈ L ↔ h * x * h⁻¹ ∈ L := mem_normalizer_iff.mp hh
  have htZ : t ∈ center L := hZ ▸ mem_zpowers t
  have hu : (⟨h * t * h⁻¹, (hmem t).mp t.2⟩ : L) ∈ center L := by
    rw [mem_center_iff]
    intro m
    have hm' : h⁻¹ * m * h ∈ L := by
      refine (hmem _).mpr ?_
      rw [show h * (h⁻¹ * m * h) * h⁻¹ = m by group]
      exact m.2
    have htc := congrArg Subtype.val (mem_center_iff.mp htZ ⟨h⁻¹ * m * h, hm'⟩)
    simp only [Subgroup.coe_mul] at htc
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    calc (m : G) * (h * t * h⁻¹) = h * ((h⁻¹ * m * h) * t) * h⁻¹ := by group
      _ = h * (t * (h⁻¹ * m * h)) * h⁻¹ := by rw [htc]
      _ = h * t * h⁻¹ * m := by group
  rw [hZ] at hu
  rcases ProperTwoGeneratedCore.involution_zpowers_elements ht hu with h1 | h1
  · exfalso
    have h1' : h * (t : G) * h⁻¹ = 1 := congrArg Subtype.val h1
    have ht1 : (t : G) = 1 := by
      calc (t : G) = h⁻¹ * (h * t * h⁻¹) * h := by group
        _ = 1 := by rw [h1']; group
    have : t = 1 := Subtype.ext ht1
    rw [this, orderOf_one] at ht
    exact absurd ht (by norm_num)
  · exact congrArg Subtype.val h1

end CFSG.ComponentClassification.M12Cover.CyclicKernel
