module

public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Data.Fintype.Perm

/-!
# `CFSG.perm_six_pow_nine`

A lemma about notions from `Mathlib.Algebra.Group.End`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem perm_six_pow_nine : ∀ y : Equiv.Perm (Fin 6), y ^ 9 = 1 → y ^ 3 = 1 := by
  decide +kernel

end CFSG
