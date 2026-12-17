module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.DegreeSum`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.DegreeSum` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma a8g_zmod_smul_eq_nsmul (c : ZMod 7) (v : Fin 4 → ZMod 7) :
    c • v = c.val • v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 7), ZMod.natCast_zmod_val]

end CFSG
