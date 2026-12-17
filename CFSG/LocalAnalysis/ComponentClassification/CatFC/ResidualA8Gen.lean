module

public import CFSG.Sporadic.SuzOddCore.CompQuot
public import CFSG.Adapters.QiuzhenLegacy.GorensteinWalter.ConjClassCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

namespace CFSG.ComponentClassification.CatFC.ResidualA8

open CFSG CFSG.LocalCores Subgroup

@[expose] def cycleThreeFive : Equiv.Perm (Fin 8) :=
  (Equiv.swap 0 1 * Equiv.swap 1 2) *
    (Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6 * Equiv.swap 6 7)

theorem cycleThreeFive_mem : cycleThreeFive ∈ alternatingGroup (Fin 8) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

set_option maxRecDepth 100000 in
theorem cycleThreeFive_pow_fifteen : cycleThreeFive ^ 15 = 1 := by decide

set_option maxRecDepth 100000 in
theorem cycleThreeFive_pow_three : cycleThreeFive ^ 3 ≠ 1 := by decide

set_option maxRecDepth 100000 in
theorem cycleThreeFive_pow_five : cycleThreeFive ^ 5 ≠ 1 := by decide

theorem orderOf_cycleThreeFive : orderOf cycleThreeFive = 15 := by
  have h1 : orderOf cycleThreeFive ∣ 15 := orderOf_dvd_of_pow_eq_one cycleThreeFive_pow_fifteen
  have h2 : ¬ orderOf cycleThreeFive ∣ 3 := fun h =>
    cycleThreeFive_pow_three (orderOf_dvd_iff_pow_eq_one.1 h)
  have h3 : ¬ orderOf cycleThreeFive ∣ 5 := fun h =>
    cycleThreeFive_pow_five (orderOf_dvd_iff_pow_eq_one.1 h)
  have h4 : orderOf cycleThreeFive ∈ Nat.divisors 15 := Nat.mem_divisors.2 ⟨h1, by norm_num⟩
  have hd : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hd] at h4
  simp only [Finset.mem_insert, Finset.mem_singleton] at h4
  rcases h4 with h | h | h | h
  · rw [h] at h2
    exact absurd (one_dvd 3) h2
  · rw [h] at h2
    exact absurd (dvd_refl 3) h2
  · rw [h] at h3
    exact absurd (dvd_refl 5) h3
  · exact h

theorem alt_eight_exists_order_fifteen : ∃ g : alternatingGroup (Fin 8), orderOf g = 15 := by
  refine ⟨⟨cycleThreeFive, cycleThreeFive_mem⟩, ?_⟩
  rw [← Subgroup.orderOf_coe]
  exact orderOf_cycleThreeFive

theorem no_order_fifteen_of_classes {G : Type*} [Group G] [Finite G] {c : ℕ}
    (e : Fin c ≃ ConjClasses G) (s : Fin c → ℕ) (hs : ∀ l, Nat.card (e l).carrier = s l)
    (l₀ : Fin c) (hl₀ : e l₀ = ConjClasses.mk 1)
    (h : ∀ l, l ≠ l₀ → ¬ 15 ∣ Nat.card G / s l) (g : G) : orderOf g ≠ 15 := by
  intro hg
  obtain ⟨l, hl⟩ := e.surjective (ConjClasses.mk g)
  by_cases hl0 : l = l₀
  · subst hl0
    rw [hl₀, ConjClasses.mk_eq_mk_iff_isConj] at hl
    have hg1 : g = 1 := isConj_one_right.1 hl
    rw [hg1, orderOf_one] at hg
    exact absurd hg (by norm_num)
  · have hcard := card_carrier_mul_card_centralizer g
    rw [← hl, hs l] at hcard
    have hn : 0 < Nat.card G := Nat.card_pos
    have hpos : 0 < s l := by
      rcases Nat.eq_zero_or_pos (s l) with h0 | h0
      · rw [h0, zero_mul] at hcard
        omega
      · exact h0
    have hdiv : Nat.card G / s l = Nat.card (centralizer ({g} : Set G)) :=
      Nat.div_eq_of_eq_mul_right hpos hcard.symm
    have hmem : g ∈ centralizer ({g} : Set G) := mem_centralizer_singleton_iff.2 rfl
    have h15 : 15 ∣ Nat.card (centralizer ({g} : Set G)) := by
      have h1 := orderOf_dvd_natCard (⟨g, hmem⟩ : centralizer ({g} : Set G))
      rw [Subgroup.orderOf_mk, hg] at h1
      exact h1
    exact h l hl0 (hdiv ▸ h15)

theorem not_equiv_alt_eight_of_classes {G : Type*} [Group G] [Finite G] {c : ℕ}
    (e : Fin c ≃ ConjClasses G) (s : Fin c → ℕ) (hs : ∀ l, Nat.card (e l).carrier = s l)
    (l₀ : Fin c) (hl₀ : e l₀ = ConjClasses.mk 1)
    (h : ∀ l, l ≠ l₀ → ¬ 15 ∣ Nat.card G / s l) :
    ¬ Nonempty (G ≃* alternatingGroup (Fin 8)) := by
  rintro ⟨φ⟩
  obtain ⟨a, ha⟩ := alt_eight_exists_order_fifteen
  exact no_order_fifteen_of_classes e s hs l₀ hl₀ h (φ.symm a)
    (by rw [MulEquiv.orderOf_eq]; exact ha)

@[expose] def NoAltEightComponent (G : Type*) [Group G] : Prop :=
  ∀ B : Subgroup G, IsComponent B → ¬ Nonempty (B ⧸ center B ≃* alternatingGroup (Fin 8))

theorem NoAltEightComponent.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : NoAltEightComponent H) : NoAltEightComponent G := by
  rintro B hB ⟨φ⟩
  let ψ : B ⧸ center B ≃* (B.map e.toMonoidHom) ⧸ center (B.map e.toMonoidHom) :=
    QuotientGroup.congr _ _ (B.equivMapOfInjective e.toMonoidHom e.injective)
      (Subgroup.map_center_eq _)
  exact h (B.map e.toMonoidHom) (isComponent_map_mulEquiv e hB) ⟨ψ.symm.trans φ⟩

theorem NoAltEightComponent.of_no_component {G : Type*} [Group G]
    (h : ∀ B : Subgroup G, ¬ IsComponent B) : NoAltEightComponent G :=
  fun B hB _ => h B hB

theorem NoAltEightComponent.of_surjective_simple {E K : Type*} [Group E] [Group K] [Finite E]
    (ρ : E →* K) (hρ : Function.Surjective ρ) (hker : Group.IsSolvable ρ.ker)
    (D : Subgroup K) (hDi : D.index = 2) (hDs : IsSimpleGroup D)
    (hDnc : ∃ a b : D, a * b ≠ b * a) (hD : ¬ Nonempty (D ≃* alternatingGroup (Fin 8))) :
    NoAltEightComponent E := by
  rintro B hB ⟨φ⟩
  obtain ⟨ψ⟩ := quotient_center_equiv_of_component ρ hρ hker D hDi hDs hDnc hB
  exact hD ⟨ψ.symm.trans φ⟩

end CFSG.ComponentClassification.CatFC.ResidualA8
