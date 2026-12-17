module

public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `CFSG.mat_orders9`

A lemma about notions from `Mathlib.FieldTheory.Finite.Basic`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem mat_orders9 : ∀ a b c d e f g h i : ZMod 2,
    (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) (ZMod 2)).det = 1 →
    (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 4 = 1 ∨
      (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 3 = 1 ∨
      (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 7 = 1 := by
  decide

end CFSG

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_mat_orders (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : M.det = 1) :
    M ^ 4 = 1 ∨ M ^ 3 = 1 ∨ M ^ 7 = 1 := by
  have := mat_orders9 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2)
    (M 2 0) (M 2 1) (M 2 2)
  rw [← Matrix.eta_fin_three M] at this
  exact this h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
