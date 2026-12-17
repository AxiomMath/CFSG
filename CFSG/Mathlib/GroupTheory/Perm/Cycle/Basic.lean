module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.IntervalCases
public import Init.BinderNameHint
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.Cycle.Basic`

Lemmas about notions from `Mathlib.GroupTheory.Perm.Cycle.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem sign_eq_one_of_odd {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : Odd (orderOf σ)) :
    Equiv.Perm.sign σ = 1 := by
  have h1 : Equiv.Perm.sign σ ^ orderOf σ = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · exact h2
  · rw [h2, h.neg_one_pow] at h1
    exact absurd h1 (by decide)

open Equiv Equiv.Perm in
theorem sign_eq_one_of_odd' {β : Type*} [Fintype β] [DecidableEq β] {v : Perm β}
    (hv : Odd (orderOf v)) : Perm.sign v = 1 := by
  have h1 : Perm.sign v ^ orderOf v = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Perm.sign v) with h | h
  · exact h
  · rw [h, hv.neg_one_pow] at h1
    exact absurd h1 (by decide)

theorem sign_eq_one_of_odd_orderOf {σ : Equiv.Perm (Fin 3)} (h : Odd (orderOf σ)) :
    Equiv.Perm.sign σ = 1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : Equiv.Perm.sign σ ^ orderOf σ = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [hk, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul] at h1
  exact h1

section

open Equiv Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sign_eq_neg_one_of_orderOf_eq_four {s : Perm α} (hs : orderOf s = 4)
    (hsupp : s.supportFinset.card ≤ 4) : sign s = -1 := by
  have h4 : 4 ∈ s.cycleType := by
    by_contra h4
    have hdvd : s.cycleType.lcm ∣ 2 := by
      refine Multiset.lcm_dvd.2 fun c hc => ?_
      have h1 : c ∣ 4 := hs ▸ Equiv.Perm.dvd_of_mem_cycleType hc
      have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
      have h3 : c ≤ 4 := Nat.le_of_dvd (by norm_num) h1
      have h5 : c ≠ 4 := fun h => h4 (h ▸ hc)
      interval_cases c
      · exact dvd_refl 2
      · exact absurd h1 (by norm_num)
      · exact absurd rfl h5
    rw [Equiv.Perm.lcm_cycleType, hs] at hdvd
    exact absurd hdvd (by norm_num)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h4
  have hsum : s.cycleType.sum = s.supportFinset.card := Equiv.Perm.sum_cycleType s
  rw [ht, Multiset.sum_cons] at hsum
  have ht0 : t = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc' : c ∈ s.cycleType := by rw [ht]; exact Multiset.mem_cons_of_mem hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc'
    have : c ≤ t.sum := Multiset.le_sum_of_mem hc
    omega
  rw [Equiv.Perm.sign_of_cycleType, ht, ht0]
  rfl

end

section

open Subgroup Equiv Equiv.Perm Nat in
theorem exists_odd_mem_centralizer_perm {n : ℕ} (π : Perm (Fin n)) (h : π * π = 1)
    (h1 : π ≠ 1) :
    ∃ t ∈ centralizer ({π} : Set (Perm (Fin n))), sign t = -1 := by
  obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := by
    by_contra hcon
    push Not at hcon
    exact h1 (Equiv.ext hcon)
  refine ⟨swap x (π x), ?_, Equiv.Perm.sign_swap hx.symm⟩
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, mul_swap_eq_swap_mul]
  have hpp : π (π x) = x := by
    have := congrArg (fun f : Perm (Fin n) => f x) h
    simpa using this
  rw [hpp, swap_comm]

end

end CFSG
