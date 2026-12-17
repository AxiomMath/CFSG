module

public import Init.Data.Zero
public import Mathlib.Data.Fintype.Perm

/-!
# `CFSG.perm5_pow_sixty`

A lemma about notions from `Mathlib.Algebra.Group.End`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

open Equiv in
theorem perm5_pow_sixty : ∀ x : Perm (Fin 5), x ^ 60 = 1 := by decide +kernel

end CFSG
