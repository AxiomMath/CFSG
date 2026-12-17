module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.SimpLemmas
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# Supplementary lemmas for `Mathlib.Data.Set.Operations`

Lemmas about notions from `Mathlib.Data.Set.Operations` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem set_range_fin_two {α : Type} (g : Fin 2 → α) : Set.range g = {g 0, g 1} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end CFSG
