module

public import CFSG.LocalAnalysis.StandardType.GGA8NbrCoordDefs
import CFSG.Foundations.FactPrime
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open CFSG.StandardType
open Matrix

public theorem om8_vecMul_a8PermMat (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ZMod 7) (j : Fin 4) :
    vecMul v (a8PermMat σ) j = v (σ.symm j) := by
  have h : a8PermMat σ = σ.permMatrix (ZMod 7) := by
    ext i j
    simp [a8PermMat, Equiv.Perm.permMatrix, eq_comm]
  rw [h, Matrix.vecMul_permMatrix]
  rfl

end CFSG.StandardType.A8Coord
