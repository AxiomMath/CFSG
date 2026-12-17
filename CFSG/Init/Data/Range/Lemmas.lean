module


/-!
# Supplementary lemmas for `Init.Data.Range.Lemmas`

Lemmas about notions from `Init.Data.Range.Lemmas` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem forIn_rngS {β : Type} (n : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    forIn [:n] init f = forIn (List.range' 0 n) init f := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]

end CFSG
