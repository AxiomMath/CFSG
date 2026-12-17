module

public import CFSG.LieType.Universal.Unitary.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

namespace CFSG.ClassicalGroups.SUnThreeLocal
open Matrix
open CFSG.LieType.Universal.Unitary
variable {L : Type} [Field L] {n : ℕ}

public theorem antidiag_eq_permMatrix :
    (antidiag n : Matrix (Fin n) (Fin n) L) = (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix L := by
  ext a b
  by_cases h : b = Fin.rev a
  · subst h
    simp [antidiag]
  · have h' : Fin.rev a ≠ b := fun h'' => h h''.symm
    simp [antidiag, h, h']

end CFSG.ClassicalGroups.SUnThreeLocal
