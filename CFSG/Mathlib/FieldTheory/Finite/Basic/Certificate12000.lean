module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# `CFSG.certificate12000`

A lemma about notions from `Mathlib.FieldTheory.Finite.Basic`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem certificate12000 (g : GL (Fin 2) (ZMod 3))
    (hc : ∀ h : GL (Fin 2) (ZMod 3), h * g = g * h) (h1 : g ≠ 1) : g = -1 := by
  revert g
  decide +kernel

end CFSG
