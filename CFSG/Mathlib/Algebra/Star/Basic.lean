module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Star.Basic`

Lemmas about notions from `Mathlib.Algebra.Star.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Equiv in
theorem perm3_order (X : Perm (Fin 3)) (h : ∃ k : ℕ, X ^ (2 ^ k) = 1) : X ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  have hcases : ∀ Y : Perm (Fin 3), Y ^ 2 = 1 ∨ Y ^ 3 = 1 := by decide
  rcases hcases X with h2 | h3
  · exact h2
  · have h1 : orderOf X ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have h2 : orderOf X ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
    have : orderOf X = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k (by norm_num)) h1 h2
    have hX1 : X = 1 := orderOf_eq_one_iff.mp this
    rw [hX1, one_pow]

theorem perm3_sq_of_pow {σ : Equiv.Perm (Fin 3)} {k : ℕ} (h : σ ^ 2 ^ k = 1) :
    σ * σ = 1 := by
  have h4 : ∀ σ : Equiv.Perm (Fin 3), σ ^ 4 = 1 → σ * σ = 1 := by decide
  induction k generalizing σ with
  | zero =>
    have : σ = 1 := by simpa using h
    rw [this, mul_one]
  | succ k ih =>
    have h2 : (σ ^ 2) ^ 2 ^ k = 1 := by rw [← pow_mul, ← pow_succ']; exact h
    have := ih h2
    apply h4
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two σ, pow_two (σ * σ)]
    simpa [pow_two] using this

theorem perm3_sq_of_twoPow (σ : Equiv.Perm (Fin 3)) (j : ℕ) (h : σ ^ (2 ^ j) = 1) : σ ^ 2 = 1 := by
  have hc : ∀ σ : Equiv.Perm (Fin 3), σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by decide +kernel
  rcases hc σ with h2 | h3
  · exact h2
  · have hcop : Nat.Coprime 3 (2 ^ j) := Nat.Coprime.pow_right j (by norm_num)
    have := pow_gcd_eq_one.2 ⟨h3, h⟩
    rw [hcop] at this
    rw [pow_one] at this
    rw [this]
    simp

theorem perm3_sq_of_two_pow {σ : Equiv.Perm (Fin 3)} {k : ℕ} (h : σ ^ (2 ^ k) = 1) :
    σ ^ 2 = 1 := by
  have key : ∀ σ : Equiv.Perm (Fin 3), σ ^ 2 = 1 ∨ (σ ^ 3 = 1 ∧ σ ≠ 1) := by decide
  rcases key σ with h2 | ⟨h3, h1⟩
  · exact h2
  · exfalso
    have ho : orderOf σ = 3 := orderOf_eq_prime h3 h1
    have hd : orderOf σ ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h
    rw [ho] at hd
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd) (by norm_num)

theorem perm3_three_cycle_not_two_group :
    ∃ c : Equiv.Perm (Fin 3), ∀ k : ℕ, c ^ 2 ^ k ≠ 1 := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun k hk => ?_⟩
  have h3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 3 = 1 := by decide
  have hne : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord := orderOf_eq_prime h3 hne
  have hdvd : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one hk
  rw [hord] at hdvd
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

theorem perm_three_sq_of_two_pow (τ : Equiv.Perm (Fin 3)) {k : ℕ} (h : τ ^ 2 ^ k = 1) :
    τ ^ 2 = 1 := by
  have h1 : orderOf τ ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h
  have h6 : orderOf τ ∣ 2 * 3 := by
    have := orderOf_dvd_natCard τ
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at this
    exact this
  have hcop : Nat.Coprime (orderOf τ) 3 :=
    Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left k (by decide))
  exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right h6)

open Equiv in
theorem pow_45_of_odd {σ : Perm (Fin 6)} {m : ℕ} (hm : Odd m) (h : σ ^ m = 1) : σ ^ 45 = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  have h1 : orderOf σ ∣ m := orderOf_dvd_of_pow_eq_one h
  have h2 : orderOf σ ∣ 2 ^ 4 * 45 := by
    have := orderOf_dvd_card (x := σ)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have hcop : (orderOf σ).Coprime (2 ^ 4) :=
    Nat.Coprime.pow_right 4 (Nat.coprime_two_right.2 (Odd.of_dvd_nat hm h1))
  exact hcop.dvd_of_dvd_mul_left h2

open Equiv in
theorem pow_eight_of_pow {g : Perm (Fin 5)} {k : ℕ} (h : g ^ 2 ^ k = 1) : g ^ 8 = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h)
  have hcard : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hdvd : 2 ^ j ∣ 120 := hcard ▸ hj ▸ orderOf_dvd_natCard g
  have hj3 : j ≤ 3 := by
    by_contra hj3
    have : 2 ^ 4 ∣ 120 := (pow_dvd_pow 2 (by omega)).trans hdvd
    norm_num at this
  exact orderOf_dvd_iff_pow_eq_one.1 (hj ▸ pow_dvd_pow 2 hj3)

open scoped commutatorElement in
open Equiv in
theorem pow_eight_of_pow_two_pow (g : Perm (Fin 5)) (e : ℕ) (h : g ^ 2 ^ e = 1) :
    g ^ 8 = 1 := by
  have h1 : orderOf g ∣ 2 ^ e := orderOf_dvd_of_pow_eq_one h
  have h2 : orderOf g ∣ 120 := by
    have := orderOf_dvd_card (G := Perm (Fin 5)) (x := g)
    rwa [Fintype.card_perm, Fintype.card_fin, show Nat.factorial 5 = 120 by decide] at this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hk3 : k ≤ 3 := by
    by_contra hcon
    have h4 : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
    rw [hk] at h2
    have := h4.trans h2
    omega
  rw [← orderOf_dvd_iff_pow_eq_one, hk]
  exact (pow_dvd_pow 2 hk3).trans (by norm_num)

open Equiv Equiv.Perm in
theorem pow_three_of_three_pow {g : Perm (Fin 6)} {k : ℕ} (hg : g ^ 3 ^ k = 1) :
    g ^ 3 = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
  intro n hn
  have h1 : n ∣ 3 ^ k := (dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hg)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h1
  have h2 := two_le_of_mem_cycleType hn
  have h6 : 3 ^ j ≤ 6 := (le_card_supportFinset_of_mem_cycleType hn).trans
    ((Finset.card_le_univ _).trans (by simp))
  rcases j with _ | _ | j
  · norm_num at h2
  · norm_num
  · have : 9 ≤ 3 ^ (j + 2) := by
      rw [pow_add]
      exact le_mul_of_one_le_left (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
    omega

section

open Equiv in
theorem perm3_eq_one_or_involution {σ : Perm (Fin 3)} {k : ℕ} (h : σ ^ 2 ^ k = 1) : σ = 1 ∨ σ * σ = 1 := by
  by_cases h3 : σ ^ 3 = 1
  · left
    have h3' : orderOf σ ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have h2' : orderOf σ ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h
    rcases (Nat.prime_three.eq_one_or_self_of_dvd _ h3') with h | h
    · exact orderOf_eq_one_iff.mp h
    · exfalso
      rw [h] at h2'
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2'
      omega
  · right
    exact (by decide +kernel : ∀ σ : Perm (Fin 3), ¬ σ ^ 3 = 1 → σ * σ = 1) σ h3

end

end CFSG
