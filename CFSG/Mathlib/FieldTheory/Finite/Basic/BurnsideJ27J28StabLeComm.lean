module

public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# `CFSG.burnsideJ27_j28_stab_le_comm`

A lemma about notions from `Mathlib.FieldTheory.Finite.Basic`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem burnsideJ27_j28_stab_le_comm :
    ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), A.trace = 0 → ¬ (A * A = 0 ∨ A * A * A + A + 1 = 0) →
      Fintype.card {g : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) //
        (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) * A = A * (g : Matrix (Fin 3) (Fin 3) (ZMod 2))} ≤
          6 := by
  decide +kernel

end CFSG
