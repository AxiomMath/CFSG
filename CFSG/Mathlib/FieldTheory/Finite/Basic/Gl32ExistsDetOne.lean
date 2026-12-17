module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `CFSG.gl32_exists_det_one`

A lemma about notions from `Mathlib.FieldTheory.Finite.Basic`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

open scoped Matrix in
set_option maxRecDepth 100000 in
theorem gl32_exists_det_one (x x' : Fin 3 → ZMod 2)
    (hx : x ≠ 0) (hx' : x' ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) (ZMod 2), g.det = 1 ∧ g *ᵥ x = x' := by
  classical
  decide +revert

end CFSG
