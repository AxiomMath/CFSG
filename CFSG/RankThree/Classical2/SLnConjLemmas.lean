module

public import CFSG.RankThree.PartOne.KE.SLnFamily

public section

namespace CFSG.RankThree.Classical2

open scoped MatrixGroups

variable {K : Type} [Field K] {n : ℕ}

theorem conjSLn_scalar (u : Kˣ) (A : SL(n, K)) :
    conjSLn (Matrix.GeneralLinearGroup.scalar (Fin n) u) A = A := by
  apply Subtype.ext
  rw [coe_conjSLn, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.GeneralLinearGroup.coe_scalar]
  have hc : Matrix.scalar (Fin n) (u : K) * (A : Matrix (Fin n) (Fin n) K) =
      (A : Matrix (Fin n) (Fin n) K) * Matrix.scalar (Fin n) (u : K) :=
    (Matrix.scalar_commute (u : K) (fun _ => mul_comm _ _) _).eq
  rw [hc, Matrix.mul_assoc, ← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero,
    map_one, Matrix.mul_one]

theorem conjSLn_mul_scalar (M : GL (Fin n) K) (u : Kˣ) (A : SL(n, K)) :
    conjSLn (M * Matrix.GeneralLinearGroup.scalar (Fin n) u) A = conjSLn M A := by
  rw [conjSLn_mul, conjSLn_scalar]

theorem map_conjSLn (σ : K →+* K) (M : GL (Fin n) K) (A : SL(n, K)) :
    Matrix.SpecialLinearGroup.map σ (conjSLn M A) =
      conjSLn (Matrix.GeneralLinearGroup.map σ M) (Matrix.SpecialLinearGroup.map σ A) := by
  apply Subtype.ext
  simp only [coe_conjSLn, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_mul]
  rfl

theorem conjSLn_diagGLn (d : Fin n → Kˣ) (A : SL(n, K)) :
    conjSLn (CFSG.RankThree.PartOne.KE.diagGLn d) A = CFSG.RankThree.PartOne.KE.conjDiagn d A := by
  apply Subtype.ext
  rw [coe_conjSLn, CFSG.RankThree.PartOne.KE.coe_conjDiagn]

end CFSG.RankThree.Classical2
