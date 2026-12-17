module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.IntervalCases
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.SimpLemmas
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Supplementary lemmas for `Mathlib.Data.Set.Defs`

Lemmas about notions from `Mathlib.Data.Set.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem image_two {X : Type*} (f : ℕ → X) : f '' {k | k < 2} = {f 0, f 1} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩

theorem img_eq {G : Type*} (f : ℕ → G) (a b : ℕ) (h : ∀ x, x < a ↔ 2 * x < b) :
    f '' {j | j < a} = f '' {g | 2 * g < b} := by
  congr 1
  ext x
  exact h x

theorem setOf_mem_pair {G : Type*} (a b : G) : {g | g ∈ [a, b]} = ({a, b} : Set G) := by
  ext g
  simp

section

variable {Γ : Type} [Group Γ]

omit [Group Γ] in
theorem f14c_setOf_two (u v : Γ) : {x | x ∈ [u, v]} = ({u, v} : Set Γ) := by
  ext x
  simp

omit [Group Γ] in
theorem f15a_setOf_four (u v w s : Γ) : {x | x ∈ [u, v, w, s]} = ({u, v, w, s} : Set Γ) := by
  ext x
  simp

end

section

theorem mem_one_two_three_of_dvd {m n : ℕ} (hmn : m ∣ n) (hn : n ∈ ({1, 2, 3} : Set ℕ)) :
    m ∈ ({1, 2, 3} : Set ℕ) := by
  rcases hn with rfl | rfl | rfl
  · simp [Nat.dvd_one.mp hmn]
  · rcases (Nat.dvd_prime Nat.prime_two).mp hmn with rfl | rfl <;> simp
  · rcases (Nat.dvd_prime Nat.prime_three).mp hmn with rfl | rfl <;> simp

end

end CFSG
