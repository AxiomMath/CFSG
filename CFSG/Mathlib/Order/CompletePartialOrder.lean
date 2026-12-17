module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Core

/-!
# Supplementary lemmas for `Mathlib.Order.CompletePartialOrder`

Lemmas about notions from `Mathlib.Order.CompletePartialOrder` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem s16h_iSup_ne_zero {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    (⨆ (j : Fin 2) (_ : j ≠ 0), f j) = f 1 := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    rw [hj1]
  · exact le_iSup_of_le 1 (le_iSup_of_le (by norm_num) le_rfl)

end CFSG
