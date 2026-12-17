module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace CFSG.ComponentClassification.UnbalancedCatalog.EvenLinearSL
open Matrix
variable {K : Type*} [Field K] {n : ℕ}

public theorem det_one_add_vecMulVec (x a : Fin n → K) : det (1 + vecMulVec x a) = 1 + a ⬝ᵥ x := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

end CFSG.ComponentClassification.UnbalancedCatalog.EvenLinearSL
