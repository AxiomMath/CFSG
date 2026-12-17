module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases

/-!
# Supplementary lemmas for `Mathlib.MeasureTheory.Constructions.Cylinders`

Lemmas about notions from `Mathlib.MeasureTheory.Constructions.Cylinders` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_vec_three (x : Fin 3 → ZMod 3) : x = ![x 0, x 1, x 2] := by
  ext j; fin_cases j <;> rfl

theorem vec4_eq (u : Fin 4 → ZMod 3) : u = ![u 0, u 1, u 2, u 3] := by
  funext j
  fin_cases j <;> rfl

theorem vec5_eq (w : Fin 5 → ZMod 3) : w = ![w 0, w 1, w 2, w 3, w 4] := by
  ext i
  fin_cases i <;> rfl

theorem vec_seven_eq (v : Fin 7 → ZMod 3) : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by
  funext i; fin_cases i <;> rfl

end CFSG
