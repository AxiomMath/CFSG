module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

public section

namespace CFSG

theorem diagGL_mul_mul_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
    (e : ι → kˣ) (A : GL ι k) (i j : ι) :
    ((Matrix.GeneralLinearGroup.diagonal e * A * (Matrix.GeneralLinearGroup.diagonal e)⁻¹ : GL ι k) : Matrix ι ι k) i j =
      (e i : k) * (A : Matrix ι ι k) i j * ((e j : k))⁻¹ := by
  have hD : ((Matrix.GeneralLinearGroup.diagonal e : GL ι k) : Matrix ι ι k) =
      Matrix.diagonal (fun i => (e i : k)) := Matrix.GeneralLinearGroup.coe_diagonal_apply e
  have hDi : (((Matrix.GeneralLinearGroup.diagonal e)⁻¹ : GL ι k) : Matrix ι ι k) =
      Matrix.diagonal (fun i => ((e i)⁻¹ : k)) := by
    rw [← map_inv, Matrix.GeneralLinearGroup.coe_diagonal_apply]
    simp
  rw [Units.val_mul, Units.val_mul, hD, hDi, Matrix.mul_diagonal, Matrix.diagonal_mul]

end CFSG
