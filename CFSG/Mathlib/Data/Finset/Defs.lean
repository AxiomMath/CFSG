module

public import Mathlib.Data.Finset.Defs
public import Init.Core
public import Mathlib.Data.Fintype.Defs

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.Defs`

Lemmas about notions from `Mathlib.Data.Finset.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Equiv
variable {m : ℕ}

theorem swap_mem_iff {s : Finset (Fin m)} {a b : Fin m} (hab : a ∈ s ↔ b ∈ s) (x : Fin m) :
    swap a b x ∈ s ↔ x ∈ s := by
  by_cases hxa : x = a
  · rw [hxa, swap_apply_left]
    exact hab.symm
  by_cases hxb : x = b
  · rw [hxb, swap_apply_right]
    exact hab
  rw [swap_apply_of_ne_of_ne hxa hxb]

end

section

section

open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α] {F : Finset α}

omit [Fintype α] in
theorem mem_iff_mem_of_fix {g : Perm α} (hg : ∀ i, i ∉ F → g i = i) (x : α) :
    g x ∈ F ↔ x ∈ F := by
  constructor
  · intro hx
    by_contra hxF
    rw [hg x hxF] at hx
    exact hxF hx
  · intro hx
    by_contra hgx
    have h2 : g x = x := g.injective (hg (g x) hgx)
    rw [h2] at hgx
    exact hgx hx

end

end

end CFSG
