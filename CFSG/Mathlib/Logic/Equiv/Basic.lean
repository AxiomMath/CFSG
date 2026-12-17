module

public import Mathlib.Data.Fintype.Perm
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.FinCases

/-!
# Supplementary lemmas for `Mathlib.Logic.Equiv.Basic`

Lemmas about notions from `Mathlib.Logic.Equiv.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Equiv in
theorem eq_swap01 : ∀ σ : Perm (Fin 5), σ 0 = 1 → σ 1 = 0 → σ 2 = 2 → σ 3 = 3 → σ 4 = 4 →
    σ = swap 0 1 := by
  decide +kernel

open Equiv in
theorem eq_swap23 : ∀ σ : Perm (Fin 5), σ 0 = 0 → σ 1 = 1 → σ 2 = 3 → σ 3 = 2 → σ 4 = 4 →
    σ = swap 2 3 := by
  decide +kernel

lemma swap_apply_mem_iff {Δ : Type*} [DecidableEq Δ] {s : Set Δ} {u v : Δ}
    (hu : u ∈ s) (hv : v ∈ s) (x : Δ) : Equiv.swap u v x ∈ s ↔ x ∈ s := by
  by_cases hx : x = u
  · rw [hx, Equiv.swap_apply_left]
    exact ⟨fun _ => hu, fun _ => hv⟩
  · by_cases hy : x = v
    · rw [hy, Equiv.swap_apply_right]
      exact ⟨fun _ => hv, fun _ => hu⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

section

open Equiv
variable {α : Type*} [DecidableEq α]

theorem swap_eq_swap {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) (h : swap a b = swap c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 := congrArg (fun f => f a) h
  simp only [swap_apply_left] at h1
  by_cases hac : a = c
  · subst hac
    left
    refine ⟨rfl, ?_⟩
    simpa [swap_apply_left] using h1
  · by_cases had : a = d
    · subst had
      right
      refine ⟨rfl, ?_⟩
      simpa [swap_apply_right] using h1
    · rw [swap_apply_of_ne_of_ne hac had] at h1
      exact absurd h1.symm hab

end

section

lemma l6km_eq_swap_of {n : ℕ} (τ : Equiv.Perm (Fin n)) {p q : Fin n}
    (hp : τ p = q) (hq : τ q = p)
    (hfix : ∀ k, τ k ≠ k → k = p ∨ k = q) : τ = Equiv.swap p q := by
  ext k
  by_cases hk : k = p
  · subst hk
    rw [hp, Equiv.swap_apply_left]
  · by_cases hk' : k = q
    · subst hk'
      rw [hq, Equiv.swap_apply_right]
    · have hfixk : τ k = k := by
        by_contra hne
        rcases hfix k hne with h | h
        · exact hk h
        · exact hk' h
      rw [hfixk, Equiv.swap_apply_of_ne_of_ne hk hk']

lemma permCongr_swap' {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) :
    e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext x
  rw [Equiv.permCongr_apply, ← Equiv.symm_trans_swap_trans a b e]
  rfl

open Equiv Equiv in
theorem swap01_ne_swap23 :  swap (0 : Fin 5) 1 ≠ swap 2 3  := by
  decide +kernel

theorem swap01_two : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide

lemma swap_eq_swap_iff' {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (hcd : c ≠ d) :
    Equiv.swap a b = Equiv.swap c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha := congrArg (fun e : Equiv.Perm α => e a) h
    rw [Equiv.swap_apply_left, Equiv.swap_apply_def] at ha
    by_cases hac : a = c
    · left
      exact ⟨hac, by rw [ite_eq_left hac] at ha; exact ha⟩
    · by_cases had : a = d
      · right
        exact ⟨had, by rw [ite_eq_right hac, ite_eq_left had] at ha; exact ha⟩
      · rw [ite_eq_right hac, ite_eq_right had] at ha
        exact absurd ha.symm hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [Equiv.swap_comm]

lemma swap_eq_swap_of_lt {d : ℕ} {a b c e : Fin d} (hab : a < b) (hce : c < e)
    (h : Equiv.swap a b = Equiv.swap c e) : a = c ∧ b = e := by
  have h1 : Equiv.swap c e a = b := by rw [← h, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_def] at h1
  split_ifs at h1 with hac hae
  · exact ⟨hac, h1.symm⟩
  · exfalso
    have hlt₁ : a < c := by rwa [← h1] at hab
    have hlt₂ : c < a := by rwa [← hae] at hce
    exact lt_asymm hlt₁ hlt₂
  · exact absurd h1 hab.ne

open Equiv in
theorem swap_pair_cases {α : Type*} [DecidableEq α] {x y z w : α} (hxy : x ≠ y)
    (hzw : z ≠ w) (hne : swap x y ≠ swap z w) (hshare : ¬ (x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w)) :
    ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ swap x y = swap p q ∧ swap z w = swap p r := by
  by_cases hxz : x = z
  · subst hxz
    exact ⟨x, y, w, hxy, hzw, fun h => hne (by rw [h]), rfl, rfl⟩
  by_cases hxw : x = w
  · subst hxw
    exact ⟨x, y, z, hxy, fun h => hzw h.symm, fun h => hne (by rw [h, swap_comm]),
      rfl, swap_comm _ _⟩
  by_cases hyz : y = z
  · subst hyz
    exact ⟨y, x, w, hxy.symm, hzw, hxw, swap_comm _ _, rfl⟩
  by_cases hyw : y = w
  · subst hyw
    exact ⟨y, x, z, hxy.symm, hzw.symm, hxz, swap_comm _ _, swap_comm _ _⟩
  exact absurd ⟨hxz, hxw, hyz, hyw⟩ hshare

lemma swap_val_lt_three (l k : Fin 4) (hkl : k ≠ l) : (Equiv.swap l 3 k).val < 3 := by
  fin_cases l <;> fin_cases k <;> simp_all <;> decide

section

variable {l : ℕ}

theorem zs4d_ne_of_swap_eq {a b k : Fin l} (hab : a ≠ b) (h : Equiv.swap a b k = k) :
    k ≠ a ∧ k ≠ b := by
  constructor
  · rintro rfl
    rw [Equiv.swap_apply_left] at h
    exact hab h.symm
  · rintro rfl
    rw [Equiv.swap_apply_right] at h
    exact hab h

end

end

end CFSG
