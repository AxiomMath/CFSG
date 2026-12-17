module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix

namespace CFSG.SeitzReduction.SymplecticPilot
open Matrix
variable {K : Type} [Field K] {N : ℕ} [CharP K 2]

public theorem lagSqZero_mul_self {x y : Fin N → K} (h : y ⬝ᵥ x = 0) :
    (1 + vecMulVec x y) * (1 + vecMulVec x y) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero, add_zero, add_assoc,
    lagMat_add_self, add_zero]

end CFSG.SeitzReduction.SymplecticPilot
