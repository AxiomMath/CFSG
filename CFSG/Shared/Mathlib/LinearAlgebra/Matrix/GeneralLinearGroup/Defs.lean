module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace CFSG.RankThree.UnitaryDescent
open Matrix
variable {K : Type} [Field K] {n : ℕ}

public theorem scalar_mul_comm (c : Kˣ) (g : GL (Fin n) K) :
    GeneralLinearGroup.scalar (Fin n) c * g = g * GeneralLinearGroup.scalar (Fin n) c := by
  ext i j
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_comm]

end CFSG.RankThree.UnitaryDescent

namespace CFSG.RankThree.PartTwo.Sec4
open Matrix
variable {K : Type} [Field K]

public theorem scalar_injective_three :
    Function.Injective (GeneralLinearGroup.scalar (Fin 3) : Kˣ →* GL (Fin 3) K) := by
  intro a b h
  have := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 0 0) h
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_apply_eq] at this
  exact Units.ext this

end CFSG.RankThree.PartTwo.Sec4
