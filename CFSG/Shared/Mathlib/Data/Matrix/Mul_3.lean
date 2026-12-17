module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Semisimple
import CFSG.Mathlib.Data.Matrix.Mul

namespace CFSG.StandardType.ClassicalBlocks

public lemma ggOmW3_isSemisimple {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) (n : ℕ) (hn : (n : AlgebraicClosure K) ≠ 0) (hM : M ^ n = 1) :
    Module.End.IsSemisimple (Matrix.toLin' (M.map (algebraMap K (AlgebraicClosure K)))) := by
  have hfpow : (M.map (algebraMap K (AlgebraicClosure K))).mulVecLin ^ n = 1 := by
    have h1 : (M ^ n).map (algebraMap K (AlgebraicClosure K)) = 1 := by
      rw [hM]
      exact map_one (RingHom.mapMatrix (algebraMap K (AlgebraicClosure K)))
    rw [← Matrix.mulVecLin_pow, ← ggJSt1_map_pow, h1, Matrix.mulVecLin_one]
    rfl
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X : Polynomial (AlgebraicClosure K)) ^ n - 1) ?_ ?_
  · exact (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
  · simp [Polynomial.aeval_X, hfpow]

end CFSG.StandardType.ClassicalBlocks
