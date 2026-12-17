module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CFSG.RankThree.GF2n.Smith81
open scoped Matrix
variable {F : Type} [Field F]

public theorem exists_det_one_mulVec_eq {n n' : Fin 2 → F} (hn : n ≠ 0) (hn' : n' ≠ 0) :
    ∃ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 ∧ g *ᵥ n = n' := by
  obtain ⟨P, hP, hPn⟩ := exists_col hn
  obtain ⟨P', hP', hPn'⟩ := exists_col hn'
  refine ⟨P' * P.adjugate, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_adjugate, hP, hP']
    simp
  · have h1 : P.adjugate *ᵥ n = ![1, 0] := by
      rw [← hPn, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hP]
      simp
    rw [← Matrix.mulVec_mulVec, h1, hPn']

end CFSG.RankThree.GF2n.Smith81
