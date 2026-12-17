module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Tactic.Linarith.Frontend

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.Cycle.Type`

Lemmas about notions from `Mathlib.GroupTheory.Perm.Cycle.Type` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Equiv Equiv.Perm in
theorem apply_apply_of_cycleType {n : ℕ} {ζ : Perm (Fin n)}
    (hζ : ζ.cycleType = {2, 2, 2, 2}) (x : Fin n) : ζ (ζ x) = x := by
  have h2 : orderOf ζ = 2 := by rw [← Perm.lcm_cycleType, hζ]; decide
  have h : ζ ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one ζ
  simpa [pow_two, Perm.ext_iff] using Perm.ext_iff.mp h x

open Equiv Equiv.Perm in
theorem card_support_of_cycleType {α : Type*} [Fintype α] [DecidableEq α] {π : Perm α}
    (hπ : π.cycleType = {2, 2}) : π.supportFinset.card = 4 := by
  rw [← sum_cycleType, hπ]
  rfl

open Equiv Equiv.Perm in
theorem cycleType_eq_five {n : ℕ} (hn : n ≤ 9) {g : Perm (Fin n)} (hg : orderOf g = 5) :
    g.cycleType = {5} := by
  have hne : g ≠ 1 := by
    rintro rfl
    simp at hg
  have hmem : ∀ m ∈ g.cycleType, m = 5 := by
    intro m hm
    have h1 : m ∣ 5 := hg ▸ dvd_of_mem_cycleType hm
    have h2 := two_le_of_mem_cycleType hm
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h1 with h | h
    · omega
    · exact h
  have hrep : g.cycleType = Multiset.replicate (Multiset.card g.cycleType) 5 :=
    Multiset.eq_replicate_card.mpr hmem
  have hsum : g.cycleType.sum = g.supportFinset.card := sum_cycleType g
  have hsupp : g.supportFinset.card ≤ n := by
    have := Finset.card_le_univ g.supportFinset
    simpa using this
  have hcard : Multiset.card g.cycleType = 1 := by
    have hpos : Multiset.card g.cycleType ≠ 0 := by
      intro h0
      apply hne
      rw [← cycleType_eq_zero]
      exact Multiset.card_eq_zero.mp h0
    have : g.cycleType.sum = 5 * Multiset.card g.cycleType := by
      rw [hrep]
      simp [Multiset.sum_replicate, mul_comm]
    rw [this] at hsum
    omega
  rw [hrep, hcard]
  rfl

open Equiv Equiv.Perm in
theorem cycleType_eq_replicate {α : Type*} [Fintype α] [DecidableEq α] {π : Perm α}
    (h : π * π = 1) : π.cycleType = Multiset.replicate (π.supportFinset.card / 2) 2 := by
  have h2 : ∀ n ∈ π.cycleType, n = 2 := by
    intro n hn
    have hd := dvd_of_mem_cycleType hn
    have hle := two_le_of_mem_cycleType hn
    have ho : orderOf π ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
    have := Nat.le_of_dvd (by norm_num) (hd.trans ho)
    omega
  have hsum := sum_cycleType π
  have hrep : π.cycleType = Multiset.replicate (Multiset.card π.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, h2⟩
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [hrep, ← hsum]
  congr 1
  omega

open Equiv Equiv.Perm in
theorem cycleType_eq_replicate_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    (hσ : σ ^ 2 = 1) : σ.cycleType = Multiset.replicate (σ.supportFinset.card / 2) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := cycleType_of_pow_prime_eq_one (p := 2) hσ
  have hsum := σ.sum_cycleType
  rw [h, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [h]
  congr 1
  omega

open Equiv in
theorem cycleType_of_odd_involution {π : Perm (Fin 7)} (h2 : π * π = 1)
    (hs : Perm.sign π = -1) : π.cycleType = {2} ∨ π.cycleType = {2, 2, 2} := by
  have hall : ∀ n ∈ π.cycleType, n = 2 := by
    intro n hn
    have h1 := Perm.dvd_of_mem_cycleType hn
    have h2' : orderOf π ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, h2])
    have h3 := Perm.two_le_of_mem_cycleType hn
    have := Nat.le_of_dvd (by norm_num) (h1.trans h2')
    omega
  obtain ⟨k, hk⟩ : ∃ k, Multiset.card π.cycleType = k := ⟨_, rfl⟩
  have hrep : π.cycleType = Multiset.replicate k 2 := hk ▸ Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hsum : π.cycleType.sum = 2 * k := by rw [hrep, Multiset.sum_replicate, smul_eq_mul]; ring
  have hle : 2 * k ≤ 7 := by
    have := Perm.sum_cycleType_le π
    rw [hsum] at this; simpa using this
  have hsign := Perm.sign_of_cycleType π
  rw [hs, hsum, hk] at hsign
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · exact absurd hsign (by decide)
  · left; rw [hrep]; rfl
  · exact absurd hsign (by decide)
  · right; rw [hrep]; rfl

open Equiv in
theorem cycleType_of_orderOf_eq_three {σ : Perm (Fin 7)} (h : orderOf σ = 3) :
    σ.cycleType = {3} ∨ σ.cycleType = {3, 3} := by
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (h ▸ Nat.prime_three)
  rw [h] at hn
  have hsum := Equiv.Perm.sum_cycleType_le σ
  rw [hn, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul] at hsum
  have hn1 : n ≤ 1 := by omega
  interval_cases n
  · left; rw [hn]; rfl
  · right; rw [hn]; rfl

open Equiv in
open Equiv.Perm in
theorem cycleType_of_orderOf_three {σ : Perm (Fin 6)} (h : orderOf σ = 3) :
    σ.cycleType = {3} ∨ σ.cycleType = {3, 3} := by
  obtain ⟨n, hn⟩ := cycleType_prime_order (σ := σ) (by rw [h]; norm_num)
  rw [h] at hn
  have hs := sum_cycleType_le σ
  rw [hn, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hs
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · left
    rw [hn]
    rfl
  · right
    rw [hn]
    rfl

theorem cycleType_of_prime_order {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : ℕ} (hp : p.Prime)
    (hσ : orderOf σ = p) : ∃ k : ℕ, σ.cycleType = Multiset.replicate k p ∧ k * p ≤ n := by
  have hall : ∀ c ∈ σ.cycleType, c = p := fun c hc => by
    have h1 : c ∣ p := by
      have h := Multiset.dvd_lcm hc
      rwa [Equiv.Perm.lcm_cycleType, hσ] at h
    rcases (Nat.dvd_prime hp).1 h1 with h | h
    · have := Equiv.Perm.two_le_of_mem_cycleType hc
      omega
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, σ.cycleType = Multiset.replicate k p :=
    ⟨σ.cycleType.card, Multiset.eq_replicate.2 ⟨rfl, hall⟩⟩
  refine ⟨k, hk, ?_⟩
  have hsum := Equiv.Perm.sum_cycleType_le σ
  rw [hk, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

open Equiv in
theorem fixed_unique_of_cycleType_two_four {σ : Perm (Fin 9)}
    (hσ : σ.cycleType = {2, 2, 2, 2}) {i j : Fin 9} (hi : σ i = i) (hj : σ j = j) : i = j := by
  by_contra hij
  have h8 : σ.supportFinset.card = 8 := by
    rw [← Perm.sum_cycleType, hσ]
    rfl
  have hsub : σ.supportFinset ⊆ (Finset.univ.erase i).erase j := by
    intro k hk
    rw [Perm.mem_supportFinset_iff] at hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hk (h ▸ hj), fun h => hk (h ▸ hi)⟩
  have h7 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hij]), Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h7
  omega

open Equiv Equiv.Perm in
theorem isThreeCycle_conj {α : Type*} [Fintype α] [DecidableEq α] {π : Perm α}
    (h : π.IsThreeCycle) (g : Perm α) : (g * π * g⁻¹).IsThreeCycle := by
  unfold IsThreeCycle at h ⊢
  rw [cycleType_conj]
  exact h

theorem isThreeCycle_of_fix {σ : Equiv.Perm (Fin 6)} (h3 : σ ^ 3 = 1) (h1 : σ ≠ 1)
    {a b : Fin 6} (hab : a ≠ b) (ha : σ a = a) (hb : σ b = b) : σ.IsThreeCycle := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf σ = 3 := orderOf_eq_prime h3 h1
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (hord ▸ Nat.prime_three)
  have hsum := Equiv.Perm.sum_cycleType σ
  have hsub : σ.supportFinset ⊆ Finset.univ \ {a, b} := fun y hy => by
    rw [Equiv.Perm.mem_supportFinset_iff] at hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or]
    exact ⟨fun h => hy (h ▸ ha), fun h => hy (h ▸ hb)⟩
  have hcard : σ.supportFinset.card ≤ 4 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab] at h
    exact h
  rw [hn, hord, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hn0 : n = 0 := by omega
  rw [Equiv.Perm.IsThreeCycle, hn, hn0, hord]
  rfl

open Equiv Equiv.Perm in
theorem ne_self_of_cycleType_two_four {σ : Perm (Fin 8)} (h : σ.cycleType = {2, 2, 2, 2}) : ∀ a, σ a ≠ a := by
  have hsupp : σ.supportFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← sum_cycleType, h]; simp
  intro a
  have : a ∈ σ.supportFinset := by rw [hsupp]; exact Finset.mem_univ _
  exact mem_supportFinset_iff.mp this

open Equiv Equiv.Perm in
theorem sign_eq_one_of_cycleType_two_four {n : ℕ} {σ : Perm (Fin n)}
    (h : σ.cycleType = {2, 2, 2, 2}) : Perm.sign σ = 1 := by
  rw [Perm.sign_of_cycleType, h]
  decide

section

open Equiv Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycleType_eq_replicate_of_mul_self {σ : Perm α} (hσ : σ * σ = 1) :
    σ.cycleType = Multiset.replicate σ.cycleType.card 2 := by
  rw [Multiset.eq_replicate_card]
  intro m hm
  have h1 : m ∣ orderOf σ := Equiv.Perm.dvd_of_mem_cycleType hm
  have h2 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hσ)
  have h3 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
  have h4 : m ∣ 2 := h1.trans h2
  exact (Nat.le_of_dvd (by norm_num) h4).antisymm h3

end

section

open scoped commutatorElement
open Equiv Equiv.Perm
variable {m : ℕ}

theorem cycleType_involution {π : Perm (Fin m)} (hπ2 : π * π = 1) :
    π.cycleType = Multiset.replicate (Multiset.card π.cycleType) 2 := by
  rw [Multiset.eq_replicate]
  refine ⟨rfl, fun n hn => ?_⟩
  have h1 : n ∣ orderOf π := dvd_of_mem_cycleType hn
  have h2 : orderOf π ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hπ2)
  have h3 := two_le_of_mem_cycleType hn
  have := Nat.le_of_dvd (by norm_num) (h1.trans h2)
  omega

end

section

theorem a8_cent33 (g : Equiv.Perm (Fin 8))
    (hc : g.cycleType = {3, 3}) :
    Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 8)))) = 36 := by
  rw [Equiv.Perm.nat_card_centralizer, hc]
  decide

theorem a8_cent5 (g : Equiv.Perm (Fin 8))
    (hc : g.cycleType = {5}) :
    Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 8)))) = 30 := by
  rw [Equiv.Perm.nat_card_centralizer, hc]
  decide

theorem a8_cent7 (g : Equiv.Perm (Fin 8))
    (hc : g.cycleType = {7}) :
    Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 8)))) = 7 := by
  rw [Equiv.Perm.nat_card_centralizer, hc]
  decide

open Equiv Finset in
theorem cycleType_eq_of_orderOf {x : Perm (Fin 9)} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : orderOf x = p) : x.cycleType = {p} := by
  obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (hx ▸ hp)
  rw [hx] at hn
  have hle : x.cycleType.sum ≤ 9 := by
    rw [Perm.sum_cycleType]
    exact (card_le_univ _).trans (by simp)
  rw [hn, Multiset.sum_replicate, smul_eq_mul] at hle
  have : n = 0 := by nlinarith
  subst this
  simpa using hn

theorem cycleType_eq_of_sq_eq_one {n : ℕ} (hn : n ≤ 7) {u : Equiv.Perm (Fin n)} (hu2 : u ^ 2 = 1)
    (hu1 : u ≠ 1) (hsign : Equiv.Perm.sign u = 1) : u.cycleType = {2, 2} := by
  have hord : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
  have hall : ∀ m ∈ u.cycleType, m = 2 := by
    intro m hm
    have h1 : m ∣ 2 := (Equiv.Perm.dvd_of_mem_cycleType hm).trans hord
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hm
    have := Nat.le_of_dvd (by norm_num) h1
    omega
  obtain ⟨k, hrep⟩ : ∃ k, u.cycleType = Multiset.replicate k 2 :=
    ⟨_, Multiset.eq_replicate_of_mem hall⟩
  have hsum : u.cycleType.sum = 2 * k := by
    rw [hrep, Multiset.sum_replicate]
    simp [mul_comm]
  have hcard : Multiset.card u.cycleType = k := by rw [hrep, Multiset.card_replicate]
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hu1
    rw [← Equiv.Perm.cycleType_eq_zero]
    rw [hrep]
    rfl
  have hkeven : Even k := by
    by_contra hke
    rw [Nat.not_even_iff_odd] at hke
    rw [Equiv.Perm.sign_of_cycleType, hsum, hcard] at hsign
    have : Odd (2 * k + k) := by
      obtain ⟨m, hm⟩ := hke
      exact ⟨3 * m + 1, by omega⟩
    rw [Odd.neg_one_pow this] at hsign
    exact absurd hsign (by decide)
  have hkle : 2 * k ≤ 7 := by
    rw [← hsum, Equiv.Perm.sum_cycleType]
    calc u.supportFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
      _ ≤ 7 := hn
  obtain ⟨m, hm⟩ := hkeven
  have hk2 : k = 2 := by omega
  rw [hrep, hk2]
  rfl

open Equiv Equiv.Perm in
theorem cycleType_eq_replicate_two_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {x : Perm α} (hx : x ^ 2 = 1) :
    x.cycleType = Multiset.replicate (Multiset.card x.cycleType) 2 :=
  Multiset.eq_replicate_card.2 ((pow_prime_eq_one_iff (σ := x) (p := 2)).1 hx)

lemma cycleType_eq_singleton_of_prime_order (g : Equiv.Perm (Fin 8)) {p : ℕ}
    (hp : p.Prime) (hp4 : 4 < p) (hg : orderOf g = p) : g.cycleType = {p} := by
  have hprime : (orderOf g).Prime := by rwa [hg]
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order hprime
  rw [hg] at hn
  have hsum : (Multiset.replicate (n + 1) p).sum ≤ 8 := by
    have h := Equiv.Perm.sum_cycleType_le g
    rw [hn] at h
    simpa using h
  simp only [Multiset.sum_replicate, smul_eq_mul] at hsum
  have hp5 : 5 ≤ p := by omega
  have h5 : (n + 1) * 5 ≤ 8 := (Nat.mul_le_mul_left (n + 1) hp5).trans hsum
  have hn0 : n = 0 := by omega
  rw [hn0] at hn
  simpa only [Nat.zero_add, Multiset.replicate_one] using hn

lemma cycleType_mul_swap_swap (a b c d : Fin 8) (hab : a ≠ b) (hcd : c ≠ d)
    (h : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d)) :
    (Equiv.swap a b * Equiv.swap c d).cycleType = {2, 2} := by
  rw [Equiv.Perm.Disjoint.cycleType_mul h, (Equiv.Perm.isCycle_swap hab).cycleType,
    (Equiv.Perm.isCycle_swap hcd).cycleType, Equiv.Perm.card_supportFinset_swap hab,
    Equiv.Perm.card_supportFinset_swap hcd]
  norm_num [Multiset.replicate_succ]

theorem cycleType_s2 :
    (Equiv.swap (0 : Fin 8) 1 * Equiv.swap 2 3).cycleType = Multiset.replicate 2 2 :=
  Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)

theorem cycleType_swap8 {x y : Fin 8} (h : x ≠ y) :
    (Equiv.swap x y).cycleType = {2} :=
  Equiv.Perm.isSwap_iff_cycleType.1 (Equiv.Perm.swap_isSwap_iff.2 h)

theorem doubleTransposition_pair :
    ∃ π₁ π₂ : Equiv.Perm (Fin 5),
      π₁.cycleType = ({2, 2} : Multiset ℕ) ∧ π₂.cycleType = ({2, 2} : Multiset ℕ) ∧
        orderOf (π₁ * π₂) = 5 := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 4, ?_, ?_, ?_⟩
  · exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  · exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime
    · decide
    · decide

open Equiv Equiv.Perm in
theorem exists_cycleType_replicate_two {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    (h : orderOf σ = 2) : ∃ k, σ.cycleType = Multiset.replicate (k + 1) 2 := by
  have := cycleType_prime_order (σ := σ) (by rw [h]; exact Nat.prime_two)
  rwa [h] at this

theorem involution_perm5 (σ : Equiv.Perm (Fin 5)) (hσ : σ ^ 2 = 1) (hσ1 : σ ≠ 1) :
    σ.IsSwap ∨ σ.cycleType = ({2, 2} : Multiset ℕ) := by
  have hcyc : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one hσ
  have hcard : σ.cycleType.card ≤ 2 := by
    have hsum : (Multiset.replicate σ.cycleType.card 2).sum = σ.supportFinset.card := by
      rw [← hcyc]; exact σ.sum_cycleType
    have hsum2 : 2 * σ.cycleType.card = σ.supportFinset.card := by
      rw [← hsum, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      ring
    have hle : σ.supportFinset.card ≤ 5 := by
      simpa using Finset.card_le_univ σ.supportFinset
    omega
  have hcases : σ.cycleType.card = 0 ∨ σ.cycleType.card = 1 ∨ σ.cycleType.card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · rw [h0] at hcyc
    simp at hcyc
    exact absurd hcyc hσ1
  · left
    rw [Equiv.Perm.isSwap_iff_cycleType]
    rw [h1] at hcyc
    simpa using hcyc
  · right
    rw [h2] at hcyc
    simpa using hcyc

theorem isConj_of_cycleType_two_two {π π' : Equiv.Perm (Fin 5)}
    (h : π.cycleType = ({2, 2} : Multiset ℕ)) (h' : π'.cycleType = ({2, 2} : Multiset ℕ)) :
    IsConj π π' :=
  Equiv.Perm.isConj_iff_cycleType_eq.mpr (h.trans h'.symm)

theorem isThreeCycle_swap :
    Equiv.Perm.IsThreeCycle (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2) :=
  Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := (1 : Fin 5)) (b := (0 : Fin 5))
    (c := (2 : Fin 5)) (by decide) (by decide) (by decide)

lemma isThreeCycle_swap_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c).IsThreeCycle := by
  have h3 : (Equiv.swap b a * Equiv.swap b c).IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac
  rwa [Equiv.swap_comm b a] at h3

theorem s7_sym7_cycleType_three :
    (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 2 3 * Equiv.swap 4 5).cycleType = {2, 2, 2} := by
  have hd : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 2 3) (Equiv.swap 4 5) :=
    Equiv.Perm.Disjoint.mul_left (Equiv.Perm.disjoint_swap_swap (by decide))
      (Equiv.Perm.disjoint_swap_swap (by decide))
  rw [hd.cycleType_mul, Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide),
    Equiv.Perm.isSwap_iff_cycleType.mp (Equiv.Perm.swap_isSwap_iff.mpr (by decide))]
  rfl

theorem s7_sym7_cycleType_two :
    (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 2 3).cycleType = {2, 2} :=
  Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)

/-- Two 3-cycles with the same support and agreeing at a point of the support are
equal. -/
theorem threeCycle_eq_of_agree {α : Type*} [Fintype α] [DecidableEq α]
    {g g' : Equiv.Perm α} (hg : g.IsThreeCycle) (hg' : g'.IsThreeCycle)
    (hss : g.supportFinset = g'.supportFinset) {a : α} (ha : a ∈ g.supportFinset) (hga : g' a = g a) : g = g' := by
  have ha' : a ∈ g'.supportFinset := by rwa [← hss]
  have hsupp := hg.supportFinset_eq_iff_mem_supportFinset.mpr ha
  have hnd' := hg'.nodup_iff_mem_supportFinset.mpr ha'
  have hg'ga : g' (g a) = g (g a) := by
    have h1 : g' (g a) ∈ g'.supportFinset := (Equiv.Perm.apply_mem_supportFinset).2
      (by simpa [hga] using (Equiv.Perm.apply_mem_supportFinset).2 ha')
    have h2 : g' (g a) ∉ ({a, g a} : Finset α) := by
      rw [hga] at hnd'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hnd'' : (¬a = g a ∧ ¬a = g' (g a)) ∧ ¬g a = g' (g a) := by simpa using hnd'
      exact ⟨fun h => hnd''.1.2 h.symm, fun h => hnd''.2 h.symm⟩
    rw [← hss] at h1
    rw [hsupp] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1a | h1b | h1c
    · exact (h2 (by simp [h1a])).elim
    · exact (h2 (by simp [h1b])).elim
    · exact h1c
  have hg'form : g' = Equiv.swap a (g a) * Equiv.swap (g a) (g (g a)) := by
    calc
      g' = Equiv.swap a (g' a) * Equiv.swap (g' a) (g' (g' a)) :=
        hg'.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha'
      _ = Equiv.swap a (g a) * Equiv.swap (g a) (g (g a)) := by
        rw [hga, hg'ga]
  have hgform : g = Equiv.swap a (g a) * Equiv.swap (g a) (g (g a)) := by
    exact hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha
  exact hgform.trans hg'form.symm

/-- A 3-cycle satisfies `g⁻¹ = g * g`. -/
theorem threeCycle_inv_eq_sq {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} (hg : g.IsThreeCycle) : g⁻¹ = g * g := by
  apply inv_eq_of_mul_eq_one_left (a := g * g) (b := g)
  have h3 : g ^ 3 = 1 := by simpa [hg.orderOf] using pow_orderOf_eq_one g
  simpa [pow_succ, pow_two] using h3

end

end CFSG

end

namespace CFSG.GF2Type.Smith1979W3.CaseD
open Equiv
open Equiv.Perm

public theorem cycleType_s3 :
    (swap (0 : Fin 8) 1 * swap 2 3 * swap 4 5).cycleType = Multiset.replicate 3 2 := by
  have hd : Disjoint (swap (0 : Fin 8) 1 * swap 2 3) (swap 4 5) :=
    Disjoint.mul_left
      (disjoint_swap_swap (α := Fin 8) (x := 0) (y := 1) (z := 4) (t := 5) (by decide))
      (disjoint_swap_swap (α := Fin 8) (x := 2) (y := 3) (z := 4) (t := 5) (by decide))
  rw [Disjoint.cycleType_mul hd, cycleType_s2,
    isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr (by decide : (4 : Fin 8) ≠ 5))]
  rw [← Multiset.replicate_one, ← Multiset.replicate_add]

end CFSG.GF2Type.Smith1979W3.CaseD

namespace CFSG.GF2Type.Smith1979W3.CaseD
open Equiv
open Equiv.Perm

public theorem cycleType_s4 :
    (swap (0 : Fin 8) 1 * swap 2 3 * swap 4 5 * swap 6 7).cycleType =
      Multiset.replicate 4 2 := by
  have hd : Disjoint (swap (0 : Fin 8) 1 * swap 2 3 * swap 4 5) (swap 6 7) :=
    Disjoint.mul_left
      (Disjoint.mul_left
        (disjoint_swap_swap (α := Fin 8) (x := 0) (y := 1) (z := 6) (t := 7) (by decide))
        (disjoint_swap_swap (α := Fin 8) (x := 2) (y := 3) (z := 6) (t := 7) (by decide)))
      (disjoint_swap_swap (α := Fin 8) (x := 4) (y := 5) (z := 6) (t := 7) (by decide))
  rw [Disjoint.cycleType_mul hd, cycleType_s3,
    isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr (by decide : (6 : Fin 8) ≠ 7))]
  rw [← Multiset.replicate_one, ← Multiset.replicate_add]

end CFSG.GF2Type.Smith1979W3.CaseD
