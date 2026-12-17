module


/-!
# Supplementary lemmas for `Init.Data.String.Defs`

Lemmas about notions from `Init.Data.String.Defs` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem ofList_isEmpty (l : List Char) : (String.ofList l).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons c l => simp

end CFSG
