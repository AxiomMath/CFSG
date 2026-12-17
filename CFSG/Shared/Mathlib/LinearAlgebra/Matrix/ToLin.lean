module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace CFSG
open Matrix
open Module
variable {K : Type} [Field K]

public theorem mat_ext_of_mulVec {X Y : Matrix (Fin 2) (Fin 2) K} (h : ∀ b, X *ᵥ b = Y *ᵥ b) :
    X = Y :=
  Matrix.toLin'.injective (LinearMap.ext h)

end CFSG
