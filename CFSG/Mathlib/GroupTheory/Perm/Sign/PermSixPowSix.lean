module

public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.GroupTheory.Perm.Sign

/-!
# `CFSG.perm_six_pow_six`

A lemma about notions from `Mathlib.GroupTheory.Perm.Sign`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem perm_six_pow_six : ∀ y : Equiv.Perm (Fin 6), y.sign = 1 → y ^ 6 = 1 →
    y ^ 2 = 1 ∨ y ^ 3 = 1 := by
  decide +kernel

end CFSG
