module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Parity`

Lemmas about notions from `Mathlib.Data.Fintype.Parity` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ompOrb_even_card_pair {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    Even ({a, b} : Finset α).card := by
  rw [Finset.card_insert_of_notMem (by simpa using h), Finset.card_singleton]
  exact ⟨1, rfl⟩

theorem p16_even_card_of_invol {α : Type*} [DecidableEq α] (f : α → α)
    (hff : ∀ x, f (f x) = x) : ∀ (n : ℕ) (X : Finset α), X.card = n →
      (∀ x ∈ X, f x ≠ x) → (∀ x ∈ X, f x ∈ X) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX hne hinv
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Finset.card_empty] at hX
    rw [← hX]
    exact ⟨0, rfl⟩
  · have hfx : f x ∈ X := hinv x hx
    have hxfx : f x ≠ x := hne x hx
    have hfx' : f x ∈ X.erase x := Finset.mem_erase.2 ⟨hxfx, hfx⟩
    have hcard : ((X.erase x).erase (f x)).card + 2 = X.card := by
      have h1 : (X.erase x).card = X.card - 1 := Finset.card_erase_of_mem hx
      have h2 : ((X.erase x).erase (f x)).card = (X.erase x).card - 1 :=
        Finset.card_erase_of_mem hfx'
      have h4 : 0 < (X.erase x).card := Finset.card_pos.2 ⟨f x, hfx'⟩
      omega
    have hYX : ∀ y ∈ (X.erase x).erase (f x), y ∈ X := fun y hy =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
    have hYinv : ∀ y ∈ (X.erase x).erase (f x), f y ∈ (X.erase x).erase (f x) := by
      intro y hy
      rw [Finset.mem_erase, Finset.mem_erase] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => h2 (by have := congrArg f h; rwa [hff, hff] at this),
        fun h => h1 (by have := congrArg f h; rwa [hff] at this), hinv y h3⟩
    obtain ⟨k, hk⟩ := ih ((X.erase x).erase (f x)).card (by omega) _ rfl
      (fun y hy => hne y (hYX y hy)) hYinv
    rw [← hX]
    exact ⟨k + 1, by omega⟩

end CFSG
