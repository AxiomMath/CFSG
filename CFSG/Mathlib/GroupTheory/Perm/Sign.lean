module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Option.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.Sign`

Lemmas about notions from `Mathlib.GroupTheory.Perm.Sign` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem alt3_trivial : ∀ a : Equiv.Perm (Fin 3), a * a = 1 → Equiv.Perm.sign a = 1 → a = 1 := by
  decide

open Equiv Finset in
theorem card_alt : (univ.filter fun g : Perm (Fin 6) => Perm.sign g = 1).card = 360 := by
  have h1 := two_mul_card_alternatingGroup (α := Fin 6)
  rw [Fintype.card_perm, Fintype.card_fin] at h1
  have h2 : Fintype.card (alternatingGroup (Fin 6)) =
      (univ.filter fun g : Perm (Fin 6) => Perm.sign g = 1).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g => Perm.mem_alternatingGroup)
  have h3 : Nat.factorial 6 = 720 := rfl
  omega

open Equiv in
theorem dec_sq : ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 4 = 1 → g * g = 1 := by
  decide +kernel

open Equiv in
theorem even_pow_eight : ∀ y : Perm (Fin 5), Perm.sign y = 1 → y ^ 8 = 1 → y * y = 1 := by
  decide +kernel

open Equiv Equiv.Perm in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_commuting_odd : ∀ (d : Perm (Fin 4)), (∀ i, (d * d) i ≠ i) →
    ∀ (ε : ℤˣ), ∃ u : Perm (Fin 4), sign u = ε ∧ u * (d * d) = (d * d) * u ∧
      (d * (u * d * u⁻¹)) * (d * (u * d * u⁻¹)) = 1 := by
  decide +kernel

open Equiv Equiv.Perm in
theorem exists_even_map : ∀ i j : Fin 5, ∃ g : Perm (Fin 5), sign g = 1 ∧ g i = j := by
  decide +kernel

open scoped commutatorElement in
open Equiv in
theorem exists_even_perm_moving_four : ∀ x : Fin 5, ∃ σ : Perm (Fin 5), σ.sign = 1 ∧ σ 4 = x := by
  decide +kernel

theorem exists_swap_of_sign_eq_neg_one {σ : Equiv.Perm (Fin 5)} (h2 : σ * σ = 1)
    (hs : Equiv.Perm.sign σ = -1) : ∃ a b : Fin 5, a ≠ b ∧ σ = Equiv.swap a b := by
  have key : ∀ σ : Equiv.Perm (Fin 5), σ * σ = 1 → Equiv.Perm.sign σ = -1 →
      ∃ a b : Fin 5, a ≠ b ∧ σ = Equiv.swap a b := by
    decide +kernel
  exact key σ h2 hs

open Equiv in
theorem exists_three : ∀ p : Fin 5, ∃ c : Perm (Fin 5), c p = p ∧ Perm.sign c = 1 ∧ c ^ 3 = 1 ∧
    c ≠ 1 := by
  decide +kernel

theorem four_dvd_card_support {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (h2 : σ ^ 2 = 1) (hs : Equiv.Perm.sign σ = 1) : 4 ∣ σ.supportFinset.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := Equiv.Perm.cycleType_of_pow_prime_eq_one h2
  set k := Multiset.card σ.cycleType
  have hsum : σ.supportFinset.card = k * 2 := by
    rw [← Equiv.Perm.sum_cycleType, hc, Multiset.sum_replicate, smul_eq_mul]
  have hsign := Equiv.Perm.sign_of_cycleType σ
  rw [hs, hc, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul] at hsign
  have he : Even (k * 2 + k) := by
    rcases Nat.even_or_odd (k * 2 + k) with h | h
    · exact h
    · rw [h.neg_one_pow] at hsign
      exact absurd hsign (by decide)
  have hk : Even k := by
    have h2k : Even (k * 2) := even_two.mul_left k
    exact (Nat.even_add.1 he).1 h2k
  obtain ⟨j, hj⟩ := hk
  rw [hsum, hj]
  exact ⟨j, by ring⟩

open Equiv Equiv.Perm in
set_option synthInstance.maxSize 2000 in
theorem inv_odd_isSwap : ∀ h : Perm (Fin 5), h ^ 2 = 1 → sign h = -1 →
    ∃ x y : Fin 5, x ≠ y ∧ h = swap x y := by
  decide +kernel

open Equiv in
theorem isSwap_of_mul_self_of_sign {σ : Perm (Fin 5)} (h2 : σ * σ = 1)
    (hs : Perm.sign σ = -1) : σ.IsSwap := by
  have key : ∀ σ : Perm (Fin 5), σ * σ = 1 → Perm.sign σ = -1 →
      ∃ x y : Fin 5, x ≠ y ∧ σ = swap x y := by
    decide +kernel
  obtain ⟨x, y, hxy, h⟩ := key σ h2 hs
  exact ⟨x, y, hxy, h⟩

theorem j217_sign_eq_one_of_pow_three {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ^ 3 = 1) :
    Equiv.Perm.sign π = 1 := by
  have h : Equiv.Perm.sign π ^ 3 = 1 := by rw [← map_pow, hπ, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
  · exact h1
  · rw [h1] at h
    exact absurd h (by decide)

theorem perm3_alt_pow : ∀ g h : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 →
    Equiv.Perm.sign h = 1 → h ≠ 1 → ∃ k : Fin 3, h ^ (k : ℕ) = g := by decide

set_option maxRecDepth 100000 in
theorem perm_five_swap : ∀ σ : Equiv.Perm (Fin 5), σ * σ = 1 → Equiv.Perm.sign σ = -1 →
    ∃ a b : Fin 5, a ≠ b ∧ σ = Equiv.swap a b := by
  decide

theorem perm_four_sign_of_pow_three : ∀ x : Equiv.Perm (Fin 4), x ^ 3 = 1 →
    Equiv.Perm.sign x = 1 := by
  decide

theorem perm_three_alternating_cube : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ ^ 3 = 1 := by decide

theorem pow_four_imp_pow_two :
    ∀ g : Equiv.Perm (Fin 5), Equiv.Perm.sign g = 1 → g ^ 4 = 1 → g ^ 2 = 1 := by decide +kernel

theorem s3_alt_comm : ∀ σ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
    Equiv.Perm.sign τ = 1 → σ * τ = τ * σ := by
  decide +kernel

theorem s3_sign_swap01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide

theorem sign_conj (τ σ : Equiv.Perm (Fin 7)) :
    Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

open Equiv in
theorem sign_eq_one_of_pow {σ : Perm (Fin 5)} {m : ℕ} (hm : Odd m) (h : σ ^ m = 1) :
    Perm.sign σ = 1 := by
  have h2 : Perm.sign σ ^ m = 1 := by rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1
  · exact h1
  · rw [h1, hm.neg_one_pow] at h2
    exact absurd h2 (by decide)

theorem sign_eq_one_of_pow_three : ∀ σ : Equiv.Perm (Fin 3), σ ^ 3 = 1 →
    Equiv.Perm.sign σ = 1 := by
  decide

theorem sign_eq_one_of_pow_three_eq_one {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (h : σ ^ 3 = 1) : Equiv.Perm.sign σ = 1 := by
  have h1 : Equiv.Perm.sign σ ^ 3 = 1 := by rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · exact h2
  · rw [h2] at h1
    exact absurd h1 (by decide)

theorem sign_eq_one_of_pow_three_k {α : Type*} [DecidableEq α] [Fintype α] {σ : Equiv.Perm α}
    (hσ : σ ^ 3 = 1) : Equiv.Perm.sign σ = 1 := by
  have h := congrArg Equiv.Perm.sign hσ
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · exact h1
  · rw [h1] at h
    exact absurd h (by decide)

theorem sign_eq_signAuxK {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = σ.signAux := by
  refine σ.swap_induction_on (by simp) fun π i j hne h_eq => ?_
  rw [Equiv.Perm.signAux_mul, Equiv.Perm.sign_mul, h_eq, Equiv.Perm.sign_swap hne,
    Equiv.Perm.signAux_swap hne]

theorem sign_of_pow_three {σ : Equiv.Perm (Fin 6)} (h : σ ^ 3 = 1) : Equiv.Perm.sign σ = 1 := by
  have h1 : Equiv.Perm.sign σ ^ 3 = 1 := by rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · exact h2
  · rw [h2] at h1
    exact absurd h1 (by decide)

theorem sign_swap_zero_one : Equiv.Perm.sign (Equiv.swap (0 : Fin 8) 1) = -1 :=
  Equiv.Perm.sign_swap (by decide)

open Equiv in
theorem sq_eq_one_cases : ∀ σ : Perm (Fin 4), Perm.sign σ = 1 → σ ^ 2 = 1 →
    σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
  decide +kernel

theorem sq_or_cube_of_pow_six : ∀ x : Equiv.Perm (Fin 5), Equiv.Perm.sign x = 1 →
    x ^ 6 = 1 → x ^ 2 = 1 ∨ x ^ 3 = 1 := by
  decide +kernel

section

theorem card_mod_four_of_sign_eq_one {Ψ : Type*} [Fintype Ψ] [DecidableEq Ψ]
    {σ : Equiv.Perm Ψ} (hσ2 : σ ^ 2 = 1) {ψ₀ : Ψ} (hfix : ∀ ψ, σ ψ = ψ ↔ ψ = ψ₀)
    (hsign : Equiv.Perm.sign σ = 1) : Fintype.card Ψ % 4 = 1 := by
  have hsupp : σ.supportFinset = Finset.univ.erase ψ₀ := by
    ext ψ
    simp [Equiv.Perm.mem_supportFinset_iff, hfix]
  have hcard : σ.supportFinset.card = Fintype.card Ψ - 1 := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hσ2
  have hsum := Equiv.Perm.sum_cycleType σ
  rw [hct, Multiset.sum_replicate, smul_eq_mul, hcard] at hsum
  have hs := Equiv.Perm.sign_of_cycleType σ
  rw [hsign, hct, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul] at hs
  have hev := (neg_one_pow_eq_one_iff_even (by decide)).mp hs.symm
  have hpos : 1 ≤ Fintype.card Ψ := Fintype.card_pos_iff.mpr ⟨ψ₀⟩
  obtain ⟨k, hk⟩ := hev
  omega

open Equiv Equiv.Perm in
theorem cent_alt : ∀ σ : Perm (Fin 5),
    (∀ g : Perm (Fin 5), Perm.sign g = 1 → σ * g = g * σ) → σ = 1 := by
  decide +kernel

open Equiv in
theorem certificate6 :
      ∀ t : Equiv.Perm (Fin 4), t.sign = -1 →
        t.supportFinset.card = 2 ∨ (t.supportFinset.card = 4 ∧ t ^ 2 ≠ 1) := by
  intro t ht
  revert t ht
  decide

set_option maxRecDepth 100000 in
theorem exists_alt_perm_map : ∀ p q : Fin 6, ∃ σ : Equiv.Perm (Fin 6), σ.sign = 1 ∧ σ p = q := by
  decide +kernel

theorem exists_even_conj_swap :  ∀ p q a b : Fin 6, p ≠ q → a ≠ b →
    ∃ τ : Equiv.Perm (Fin 6), τ.sign = 1 ∧ τ * Equiv.swap p q * τ⁻¹ = Equiv.swap a b  := by
  intro p q a b hpq hab
  obtain ⟨c, hc⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap hpq hab)
  rcases Int.units_eq_one_or (Equiv.Perm.sign c) with h | h
  · exact ⟨c, h, hc⟩
  · refine ⟨c * Equiv.swap p q, ?_, ?_⟩
    · simp [Equiv.Perm.sign_mul, h, Equiv.Perm.sign_swap hpq]
    · rw [← hc, ← Equiv.swap_apply_apply, ← Equiv.swap_apply_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_comm]

lemma exists_even_perm_pair :
    ∀ i j a b : Fin 5, i ≠ j → a ≠ b →
      ∃ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 ∧ σ i = a ∧ σ j = b := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem exists_five_fixing : ∀ p : Fin 6, ∃ σ : Equiv.Perm (Fin 6), σ.sign = 1 ∧ σ p = p ∧
    σ ^ 5 = 1 ∧ σ ≠ 1 := by
  decide +kernel

theorem ffOutFF6PN1_symmDiff_erase (K : Finset (Option (Fin 5))) (σ : Equiv.Perm (Fin 5))
    (h : none ∈ K ↔ Equiv.Perm.sign σ = -1) :
    symmDiff (if Equiv.Perm.sign σ = 1 then (∅ : Finset (Option (Fin 5))) else {none})
      (K.erase none) = K := by
  by_cases hn : none ∈ K
  · have hs : Equiv.Perm.sign σ = -1 := h.mp hn
    rw [ite_eq_right (by rw [hs]; decide)]
    ext x
    by_cases hx : x = none
    · subst hx; simp [Finset.mem_symmDiff, hn]
    · simp [Finset.mem_symmDiff, Finset.mem_erase, hx]
  · have hs : Equiv.Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · exact h1
      · exact absurd (h.mpr h1) hn
    rw [ite_eq_left hs, ← Finset.bot_eq_empty, bot_symmDiff, Finset.erase_eq_of_notMem hn]

open scoped commutatorElement in
open Equiv in
set_option linter.unusedSectionVars false in
theorem gl24_ord_alt5 : ∀ y : Perm (Fin 5), Perm.sign y = 1 →
    y ^ 2 = 1 ∨ y ^ 3 = 1 ∨ y ^ 5 = 1 := by
  decide +kernel

theorem pdSign_eq_one {n p : ℕ} (hp : Odd p) {σ : Equiv.Perm (Fin n)}
    (h : σ ^ p = 1) : Equiv.Perm.sign σ = 1 := by
  have h1 : Equiv.Perm.sign σ ^ p = 1 := by rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h'
  · exact h'
  · rw [h', hp.neg_one_pow] at h1
    exact absurd h1 (by decide)

open Equiv in
theorem perm5_odd_invol : ∀ σ : Perm (Fin 5), σ * σ = 1 → Perm.sign σ ≠ 1 →
    ∃ c : Perm (Fin 5), Perm.sign c = 1 ∧ c * σ * c⁻¹ = swap 0 1 := by
  decide +kernel

section

open Equiv Equiv.Perm Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem eq_one_of_sign_eq_one_of_card_support_le_two {σ : Perm α} (hσ : sign σ = 1) (h : #σ.supportFinset ≤ 2) :
    σ = 1 := by
  obtain hs | hs | hs : #σ.supportFinset = 0 ∨ #σ.supportFinset = 1 ∨ #σ.supportFinset = 2 := by omega
  · exact card_supportFinset_eq_zero.mp hs
  · exact absurd hs (card_supportFinset_ne_one σ)
  · simp [(card_supportFinset_eq_two.mp hs).sign_eq] at hσ

end

section

open scoped Pointwise
open Equiv Equiv.Perm
variable {X : Type*} {Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] in
theorem sign_mul_self_perm (σ : Perm X) : sign (σ * σ) = 1 := by
  rw [Perm.sign_mul, Int.units_mul_self]

end

end

end CFSG
