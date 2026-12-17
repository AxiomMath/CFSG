module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
import CFSG.Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.FieldTheory.Finite.GaloisField

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_map_conj_matTransvGroup_ge (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (v φ : Fin R' → GaloisField 2 f) :
    matTransvGroup (Matrix.mulVec (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) v)
        (Matrix.mulVec (Matrix.transpose
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
            Matrix (Fin R') (Fin R') (GaloisField 2 f))) φ) ≤
      Subgroup.map (MulAut.conj (Matrix.SpecialLinearGroup.toGL g)).toMonoidHom
        (matTransvGroup v φ) := by
  have hgg' : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
        Matrix (Fin R') (Fin R') (GaloisField 2 f)) *
      (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  simp only [matTransvGroup]
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro h ⟨c, hc⟩
  refine Subgroup.subset_closure ⟨(MulAut.conj (Matrix.SpecialLinearGroup.toGL g))⁻¹ h,
    ⟨c, ?_⟩, by
      simp only [MulEquiv.coe_toMonoidHom]
      exact MulEquiv.apply_symm_apply _ _⟩
  rw [bmDPS_coe_conj_toGL_inv R' f g h, hc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul,
    bmDPS_conj_vecMulVec' (GaloisField 2 f)
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
        Matrix (Fin R') (Fin R') (GaloisField 2 f))
      (g : Matrix (Fin R') (Fin R') (GaloisField 2 f))
      (Matrix.mulVec (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) v)
      (Matrix.mulVec (Matrix.transpose ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
          :
        Matrix (Fin R') (Fin R') (GaloisField 2 f))) φ),
    hgg', Matrix.mulVec_mulVec, hgg', Matrix.one_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hgg', Matrix.transpose_one,
    Matrix.one_mulVec]

end CFSG.StandardType.ClassicalPosition
