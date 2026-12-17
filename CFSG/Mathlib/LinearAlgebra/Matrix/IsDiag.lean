module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Init.Core

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.IsDiag`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.IsDiag` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem commute_of_isDiag {K : Type} [Field K] {M N : Matrix (Fin 3) (Fin 3) K} (hM : M.IsDiag)
    (hN : N.IsDiag) : M * N = N * M := by
  rw [← (Matrix.isDiag_iff_diagonal_diag M).mp hM, ← (Matrix.isDiag_iff_diagonal_diag N).mp hN,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  ring

section

open Matrix
variable {K : Type} [Field K]

theorem isDiag_mul' {A B : Matrix (Fin 3) (Fin 3) K} (hA : A.IsDiag) (hB : B.IsDiag) :
    (A * B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

end

section

open Matrix
variable {L : Type} [Field L]

theorem mul_diag_apply {A B : Matrix (Fin 3) (Fin 3) L} (hA : A.IsDiag)
    (i : Fin 3) : (A * B) i i = A i i * B i i := by
  conv_lhs => rw [← hA.diagonal_diag]
  rw [Matrix.diagonal_mul]
  rfl

end

section

open Matrix
variable {n : ℕ} {F : Type} [Field F]

theorem uni_diag_mulVec {D : Matrix (Fin n) (Fin n) F} (hD : D.IsDiag) (v : Fin n → F)
    (j : Fin n) : (D *ᵥ v) j = D j j * v j := by
  conv_lhs => rw [← hD.diagonal_diag]
  rw [mulVec_diagonal]
  rfl

end

section

theorem isDiag_mul_comm {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {A B : Matrix ι ι F} (hA : A.IsDiag) (hB : B.IsDiag) : A * B = B * A := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end

end CFSG
