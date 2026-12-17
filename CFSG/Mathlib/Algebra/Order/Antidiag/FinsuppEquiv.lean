module

public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Fin.Tuple
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# Supplementary lemmas for `Mathlib.Algebra.Order.Antidiag.FinsuppEquiv`

Lemmas about notions from `Mathlib.Algebra.Order.Antidiag.FinsuppEquiv` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {E : Type} [Field E]

theorem eq_basis_ch625 (u : Fin 2 → E) : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
  ext i
  fin_cases i <;> simp

end

end CFSG
