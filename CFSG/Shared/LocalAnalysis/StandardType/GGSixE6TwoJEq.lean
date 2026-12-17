module

public import CFSG.LocalAnalysis.StandardType.GGSixE6TwoJEq

namespace CFSG.StandardType.GGSixE6Two
open CFSG.StandardType.GGHalf
open Matrix

public theorem e6n1_resSL_transvection_omega (k l : Fin 3) (hkl : k ≠ l) :
    resSL 3 (Matrix.SpecialLinearGroup.transvection hkl f4Omega) =
      Matrix.SpecialLinearGroup.transvection (blk_ne_of_ne' hkl 0 1) (1 : F2) *
        Matrix.SpecialLinearGroup.transvection (blk_ne_of_ne' hkl 1 0) (1 : F2) *
        Matrix.SpecialLinearGroup.transvection (blk_ne_of_ne hkl 1) (1 : F2) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_resSL,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
      map_add, map_one, resMat_single_omega]
  exact (one_add_single_mul_three (a := blk k 0) (b := blk l 1) (c := blk k 1)
    (d := blk l 0) (e := blk k 1) (f := blk l 1)
    (blk_ne_of_ne hkl.symm 1) (blk_ne_of_ne hkl.symm 1)
    (blk_ne_of_ne' hkl.symm 0 1)).symm

end CFSG.StandardType.GGSixE6Two

namespace CFSG.StandardType.GGSixE6Two
open CFSG.StandardType.GGHalf
open Matrix

public theorem e6n1_resSL_transvection_one (k l : Fin 3) (hkl : k ≠ l) :
    resSL 3 (Matrix.SpecialLinearGroup.transvection hkl (1 : F4)) =
      Matrix.SpecialLinearGroup.transvection (blk_ne_of_ne hkl 0) (1 : F2) *
        Matrix.SpecialLinearGroup.transvection (blk_ne_of_ne hkl 1) (1 : F2) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_resSL,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.SpecialLinearGroup.transvection_coe, map_add, map_one, resMat_single_one]
  have hAB : Matrix.single (blk k 0) (blk l 0) (1 : F2) *
      Matrix.single (blk k 1) (blk l 1) (1 : F2) = 0 :=
    Matrix.single_mul_single_of_ne (1 : F2) (blk k 0) (blk l 0) (blk k 1)
      (blk_ne_of_ne' hkl.symm 0 1) (1 : F2)
  rw [one_add_mul_one_add hAB]

end CFSG.StandardType.GGSixE6Two
