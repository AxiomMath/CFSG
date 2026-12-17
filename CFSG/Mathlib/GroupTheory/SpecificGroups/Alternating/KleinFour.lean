module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem alt7_simple : IsSimpleGroup (alternatingGroup (Fin 7)) :=
  alternatingGroup.isSimpleGroup (by simp)

open Equiv Subgroup in
theorem exists_forall_apply_eq_of_isPGroup {F : Subgroup (alternatingGroup (Fin 9))}
    (hF : IsPGroup 2 F) : ∃ p : Fin 9, ∀ g ∈ F, (g : Perm (Fin 9)) p = p := by
  obtain ⟨p, hp⟩ := hF.nonempty_fixed_point_of_prime_not_dvd_card (Fin 9)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  exact ⟨p, fun g hg => (MulAction.mem_fixedPoints.mp hp) ⟨g, hg⟩⟩

theorem isSimpleGroup_alt5 : IsSimpleGroup (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp)

theorem isSimpleGroup_alt6 : IsSimpleGroup (alternatingGroup (Fin 6)) :=
  alternatingGroup.isSimpleGroup (by simp)

theorem isSimpleGroup_of_A7 {K : Type} [Group K] (h : Nonempty (K ≃* alternatingGroup (Fin 7))) :
    IsSimpleGroup K := by
  obtain ⟨e⟩ := h
  have : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by simp)
  exact e.isSimpleGroup

theorem isSimpleGroup_of_alt {X : Type*} [Group X] {n : ℕ} (hn : 5 ≤ n)
    (φ : X ≃* alternatingGroup (Fin n)) : IsSimpleGroup X := by
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn)
  exact φ.isSimpleGroup

theorem not_isPGroup_alt5 : ¬ IsPGroup 2 (alternatingGroup (Fin 5)) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h
  rw [Nat.card_eq_fintype_card, card_alternatingGroup] at hn
  simp at hn
  have : (60 : ℕ) = 2 ^ n := hn
  have h4 : (4 : ℕ) ∣ 2 ^ n := by rw [← this]; norm_num
  have h3 : (3 : ℕ) ∣ 2 ^ n := by rw [← this]; norm_num
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
  omega

section

open Equiv
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem isSimpleGroup_of_alt6 (φ : X ≃* alternatingGroup (Fin 6)) : IsSimpleGroup X :=
  haveI : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  MulEquiv.isSimpleGroup φ

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X] {K : Subgroup X}

theorem a5_simple (e : ↥K ≃* alternatingGroup (Fin 5)) : IsSimpleGroup ↥K :=
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  MulEquiv.isSimpleGroup e

end

section

variable {G : Type} [Group G]

theorem isPGroup_of_isKleinFour {U : Subgroup G} (hU : IsKleinFour ↥U) : IsPGroup 2 ↥U :=
  IsPGroup.of_card (n := 2) (by rw [IsKleinFour.card_four]; norm_num)

end

section

theorem alt7_not_pgroup : ¬ IsPGroup 2 ↥(alternatingGroup (Fin 7)) := by
  intro h
  have hcard : Nat.card ↥(alternatingGroup (Fin 7)) = 2520 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h
  have h3 : 3 ∣ 2 ^ n := by rw [← hn, hcard]; norm_num
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

theorem alt8_simple : IsSimpleGroup (alternatingGroup (Fin 8)) :=
  alternatingGroup.isSimpleGroup (by simp)

theorem eq_bot_of_normal_A6 {N : Subgroup ↥(alternatingGroup (Fin 6))} (hN : N.Normal)
    (h2 : IsPGroup 2 N) : N = ⊥ := by
  have : IsSimpleGroup ↥(alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by norm_num [Nat.card_fin])
  have : N.Normal := hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exact h
  · exfalso
    rw [h] at h2
    let w : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 0 2
    have hw : w.IsThreeCycle :=
      Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    let g : ↥(alternatingGroup (Fin 6)) := ⟨w, hw.mem_alternatingGroup⟩
    have hgval : (g : Equiv.Perm (Fin 6)) = w := rfl
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp h2) ⟨g, Subgroup.mem_top g⟩
    have hkg : orderOf g = 2 ^ k := by
      simpa only [Subgroup.orderOf_mk] using hk
    have hg3 : orderOf g = 3 := by
      rw [← Subgroup.orderOf_coe g, hgval]
      exact hw.orderOf
    have h3 : 3 = 2 ^ k := by
      rw [← hg3]
      exact hkg
    have hdvd : 3 ∣ 2 ^ k := by rw [← h3]
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by norm_num)

theorem not_isPGroup_top_alt6 :
    ¬ IsPGroup 2 ↥(⊤ : Subgroup (alternatingGroup (Fin 6))) := by
  intro hP
  have hc3A : Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    norm_num
  obtain ⟨k, hk⟩ := hP ⟨⟨_, hc3A⟩, Subgroup.mem_top _⟩
  have hk' : (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2) ^ 2 ^ k = 1 := by
    have := congrArg (fun y : ↥(⊤ : Subgroup (alternatingGroup (Fin 6))) =>
      ((y : alternatingGroup (Fin 6)) : Equiv.Perm (Fin 6))) hk
    simpa using this
  have h3 : (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2) ^ 3 = 1 := by decide
  have hne1 : Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 ≠ 1 := by decide
  have hord : orderOf (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2) = 3 :=
    orderOf_eq_prime h3 hne1
  have hdvd := orderOf_dvd_of_pow_eq_one hk'
  rw [hord] at hdvd
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  norm_num at h32

section

open scoped commutatorElement
open Equiv
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
theorem cbs_isSimple {X : Subgroup (MulAut V)} {k : ℕ} (hk : 5 ≤ k)
    (θ : ↥X ≃* alternatingGroup (Fin k)) : IsSimpleGroup ↥X := by
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simpa using hk)
  exact θ.isSimpleGroup

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem isPGroup_two {V : Subgroup G} (hV : IsKleinFour V) : IsPGroup 2 V :=
  IsPGroup.of_card (n := 2) (by rw [hV.card_four]; norm_num)

end

end

end CFSG

end

namespace CFSG.RankThree.PartTwo.Sec14.Desc143X.A6
open Equiv

public theorem sign_conj (g y : Perm (Fin 6)) : Perm.sign (g * y * g⁻¹) = Perm.sign y := by
  rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_comm (Perm.sign g), mul_assoc,
    Int.units_mul_self, mul_one]

end CFSG.RankThree.PartTwo.Sec14.Desc143X.A6
