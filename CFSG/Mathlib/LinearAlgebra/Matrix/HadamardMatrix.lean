module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.HadamardMatrix`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.HadamardMatrix` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cayley_hamilton_fin_three {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M ^ 3 - M.trace • M ^ 2 + M.adjugate.trace • M - M.det • (1 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  rw [Matrix.eta_fin_three M]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three] <;>
    ring

end CFSG
