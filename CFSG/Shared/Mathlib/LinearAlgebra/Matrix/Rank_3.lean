module

public import Mathlib.LinearAlgebra.Matrix.Rank
import CFSG.Mathlib.LinearAlgebra.Matrix.Rank

namespace CFSG.RankThree.PartOne.FieldFix
open Matrix
variable {F : Type*} {E : Type*} [Field F] [Field E] {m : Type*} [Fintype m] [DecidableEq m]

public theorem rank_map_eq (f : F →+* E) (M : Matrix m m F) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  have hVf : IsUnit (V.map f).det := (isUnit_iff_isUnit_det _).mp (hV.map f.mapMatrix)
  have hUf : IsUnit (U.map f).det := (isUnit_iff_isUnit_det _).mp (hU.map f.mapMatrix)
  have hE : (M.map f).rank = ((V.map f) * (M.map f) * (U.map f)).rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ hUf, rank_mul_eq_right_of_isUnit_det _ _ hVf]
  have h1 : (V * M * U).map f = ((fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0
      (0 : Matrix (Fin (Fintype.card m - M.rank)) (Fin (Fintype.card m - M.rank)) F)).submatrix
        e e).map f := by rw [h]
  simp only [Matrix.map_mul, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f)] at h1
  rw [hE, h1, rank_submatrix, rank_fromBlocks_one_zero]

end CFSG.RankThree.PartOne.FieldFix
