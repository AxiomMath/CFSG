module

public import Init.Core
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# `CFSG.A6_pow_nine`

A lemma about notions from `Mathlib.GroupTheory.SpecificGroups.Alternating`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem A6_pow_nine :
    ∀ g : alternatingGroup (Fin 6), g ^ 9 = 1 → g ^ 3 = 1 := by
  decide +kernel

end CFSG
