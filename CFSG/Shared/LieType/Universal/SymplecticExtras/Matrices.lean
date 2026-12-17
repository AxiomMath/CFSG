module

public import CFSG.LieType.Universal.SymplecticExtras.Matrices
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CFSG.Open.StatedAPI

namespace CFSG.StandardType.ClassicalPosition
open Matrix
open CFSG.LieType.Universal
open CFSG.StandardType

public theorem gSpr_mat_inv_eq {n : ℕ} {F : Type} [Field F] [CharP F 2]
    (u : ↥(CFSG.Open.StatedSp n F)) :
    (CFSG.LieType.Universal.Symplectic.SpExtras.mat n F u⁻¹) =
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) *
        (CFSG.LieType.Universal.Symplectic.SpExtras.mat n F u)ᵀ *
        (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := by
  have hsp : (CFSG.LieType.Universal.Symplectic.SpExtras.mat n F u)ᵀ *
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) *
        (CFSG.LieType.Universal.Symplectic.SpExtras.mat n F u) =
      Matrix.fromBlocks 0 1 (-1) 0 :=
    (CFSG.Open.StatedAPI.mem_statedSp_iff).1 u.2
  have h2 : ((Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) *
      (CFSG.LieType.Universal.Symplectic.SpExtras.mat n F u)ᵀ *
      Matrix.fromBlocks 0 1 (-1) 0) *
        (CFSG.LieType.Universal.Symplectic.SpExtras.mat n F u) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (Matrix.fromBlocks 0 1 (-1) 0), hsp, jMat_mul_self]
  exact (left_inv_eq_right_inv h2 (gSpr_mat_mul_inv u)).symm

end CFSG.StandardType.ClassicalPosition
