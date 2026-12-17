module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma rank_sub_one_conj {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]
    {H : Subgroup (GL ι F)} (g h : ↥H) :
    Matrix.rank (((↑(h * g * h⁻¹) : GL ι F) : Matrix ι ι F) - 1) =
      Matrix.rank (((g : GL ι F) : Matrix ι ι F) - 1) := by
  set A : Matrix ι ι F := ((h : GL ι F) : Matrix ι ι F) with hA
  set B : Matrix ι ι F := ((g : GL ι F) : Matrix ι ι F) with hB
  have hcoe : ((↑(h * g * h⁻¹) : GL ι F) : Matrix ι ι F) = A * B * A⁻¹ := by
    rw [hA, hB, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_inv]
  have hAC : A * A⁻¹ = 1 := by
    rw [hA, ← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hdetA : IsUnit A.det := by
    rw [hA, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det (h : GL ι F)).isUnit
  have hdetC : IsUnit A⁻¹.det := by
    rw [hA, ← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det ((h⁻¹ : ↥H) : GL ι F)).isUnit
  have hsub : A * B * A⁻¹ - 1 = A * (B - 1) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hAC]
  rw [hcoe, hsub, Matrix.rank_mul_eq_left_of_isUnit_det A⁻¹ (A * (B - 1)) hdetC,
    Matrix.rank_mul_eq_right_of_isUnit_det A (B - 1) hdetA]

end CFSG
