module
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Lemmas
public import Init.Data.Option.Basic


/-!
# Supplementary lemmas for `Init.Data.List.FinRange`

Lemmas about notions from `Init.Data.List.FinRange` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem finRange_three : List.finRange 3 = [0, 1, 2] := by decide

section

theorem certificate16017 :
    ∀ k : Fin 12, (List.finRange 12).find? (fun i => decide (i = k)) = some k := by
  decide +kernel

end

end CFSG
