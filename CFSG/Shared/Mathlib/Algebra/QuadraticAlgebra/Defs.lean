module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.Algebra.QuadraticAlgebra.Defs

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r7p_map_im_mul (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (A B : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra F 1 1)) :
    (A * B).map QuadraticAlgebra.im =
      A.map QuadraticAlgebra.re * B.map QuadraticAlgebra.im +
      A.map QuadraticAlgebra.im * B.map QuadraticAlgebra.re +
      A.map QuadraticAlgebra.im * B.map QuadraticAlgebra.im := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [k328r7p_im_sum]
  simp only [QuadraticAlgebra.im_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro k _; ring

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r7p_map_re_mul (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (A B : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra F 1 1)) :
    (A * B).map QuadraticAlgebra.re =
      A.map QuadraticAlgebra.re * B.map QuadraticAlgebra.re +
      A.map QuadraticAlgebra.im * B.map QuadraticAlgebra.im := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [k328r7p_re_sum]
  simp only [QuadraticAlgebra.re_mul]
  rw [Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro k _; ring

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
