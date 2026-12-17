module


/-!
# Supplementary lemmas for `Init.Data.List.OfFn`

Lemmas about notions from `Init.Data.List.OfFn` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem ofFn_range {α : Type} (n : Nat) (g : Nat → α) :
    List.ofFn (fun i : Fin n => g i.val) = (List.range n).map g := by
  apply List.ext_getElem <;> simp

end CFSG
