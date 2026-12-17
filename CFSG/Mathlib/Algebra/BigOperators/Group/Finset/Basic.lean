module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Supplementary lemmas for `Mathlib.Algebra.BigOperators.Group.Finset.Basic`

Lemmas about notions from `Mathlib.Algebra.BigOperators.Group.Finset.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cnt_dc {α β : Type*} (Z : Finset α) (F : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ b ∈ F, (Z.filter (fun a => R a b)).card = ∑ a ∈ Z, (F.filter (fun b => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem pair_le_sum {J' : Finset ℕ} (h2 : 2 ≤ J'.card) {b : ℕ} (hb : b ∈ J') :
    2 ^ b < ∑ i ∈ J', 2 ^ i := by
  obtain ⟨c, hc, hcb⟩ : ∃ c ∈ J', c ≠ b := by
    by_contra hcon
    push Not at hcon
    have : J'.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => (hcon x hx).trans (hcon y hy).symm
    omega
  have hsub : ({b, c} : Finset ℕ) ⊆ J' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := Finset.sum_le_sum_of_subset (f := fun i => 2 ^ i) hsub
  rw [Finset.sum_pair (Ne.symm hcb)] at h1
  have : 0 < 2 ^ c := by positivity
  omega

open Finset in
theorem sum_bits (x N : ℕ) :
    ∑ j ∈ range N, x / 2 ^ j % 2 = #((range N).filter (fun j => x.testBit j = true)) := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

section

theorem r871shp_card_filter_eq_one {ι : Type} (t : Finset ι) (f : ι → ℕ)
    (hf : ∀ A ∈ t, f A ≤ 1) (h1 : ∑ A ∈ t, f A = 1) :
    (t.filter fun A => 1 ≤ f A).card = 1 := by
  have hb : (∑ A ∈ t, if 1 ≤ f A then 1 else 0) =
      (t.filter fun A => 1 ≤ f A).card := by
    simp
  rw [← hb]
  trans ∑ A ∈ t, f A
  · refine Finset.sum_congr rfl fun A hA => ?_
    have := hf A hA
    by_cases h : 1 ≤ f A
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  · exact h1

theorem r871shp_card_filter_of_sum {ι : Type} (t : Finset ι) (f : ι → ℕ)
    (hf : ∀ A ∈ t, f A ≤ 1) (h2 : 2 ≤ ∑ A ∈ t, f A) :
    2 ≤ (t.filter fun A => 1 ≤ f A).card := by
  have hb : (∑ A ∈ t, if 1 ≤ f A then 1 else 0) =
      (t.filter fun A => 1 ≤ f A).card := by
    simp
  rw [← hb]
  refine h2.trans ?_
  refine Finset.sum_le_sum fun A hA => ?_
  have := hf A hA
  by_cases h : 1 ≤ f A
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

end

end CFSG
