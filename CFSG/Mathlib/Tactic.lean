module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Supplementary lemmas for `Mathlib.Tactic`

Lemmas about notions from `Mathlib.Tactic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem bmDPS_finrank_range_mulVecLin_eq_rank (f : ℕ) {ι : Type*} [Fintype ι]
    (M : Matrix ι ι (GaloisField 2 f)) :
    M.rank = Module.finrank (GaloisField 2 f) (LinearMap.range (Matrix.mulVecLin M)) := by
  rw [← Matrix.rank_transpose M, ← Matrix.finrank_span_range_row (Matrix.transpose M),
    Matrix.row_transpose, ← Matrix.range_mulVecLin M]

theorem bmdual_rank_inv_transpose_sub_one (m f : ℕ)
    (x : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
    (Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
        Matrix (Fin m) (Fin m) (GaloisField 2 f)) - 1).rank =
      ((x : Matrix (Fin m) (Fin m) (GaloisField 2 f)) - 1).rank := by
  have htrans : Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
        Matrix (Fin m) (Fin m) (GaloisField 2 f)) - 1 =
      Matrix.transpose (((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
        Matrix (Fin m) (Fin m) (GaloisField 2 f)) - 1) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [htrans, Matrix.rank_transpose]
  have hxunit : IsUnit (((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
      Matrix (Fin m) (Fin m) (GaloisField 2 f))).det := by
    rw [Matrix.SpecialLinearGroup.det_coe]
    exact isUnit_one
  have hrel : ((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
        Matrix (Fin m) (Fin m) (GaloisField 2 f)) - 1 =
      ((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
        Matrix (Fin m) (Fin m) (GaloisField 2 f)) *
      ((x : Matrix (Fin m) (Fin m) (GaloisField 2 f)) - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    have hmul : ((x⁻¹ : Matrix.SpecialLinearGroup (Fin m) (GaloisField 2 f)) :
        Matrix (Fin m) (Fin m) (GaloisField 2 f)) *
        (x : Matrix (Fin m) (Fin m) (GaloisField 2 f)) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    rw [hmul]
    ext i j
    simp only [Matrix.sub_apply]
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  rw [hrel, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hxunit]

end CFSG

end

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_finrank_range_toLin_eq_rank (f : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Matrix ι ι (GaloisField 2 f)) :
    Module.finrank (GaloisField 2 f) (LinearMap.range (Matrix.toLin' e)) = e.rank := by
  have h : Matrix.toLin' e = Matrix.mulVecLin e := by
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply']
  rw [h, bmDPS_finrank_range_mulVecLin_eq_rank f e]

end CFSG.StandardType.ClassicalPosition
