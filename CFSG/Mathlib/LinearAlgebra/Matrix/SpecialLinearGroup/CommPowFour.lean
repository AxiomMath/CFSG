module

public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# `CFSG.comm_pow_four`

A lemma about notions from `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

open scoped MatrixGroups commutatorElement in
theorem comm_pow_four : ∀ a b : SL(2, ZMod 3), ⁅a, b⁆ ^ 4 = 1 := by decide +kernel

end CFSG
