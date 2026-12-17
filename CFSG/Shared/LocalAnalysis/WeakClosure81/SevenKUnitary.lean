module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.LocalAnalysis.WeakClosure81.SevenKUnitary

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.LocalAnalysis.WeakClosure81.SevenK
open Matrix

public theorem nine3_isUnitaryTransvectionIn_conj {m n : ℕ} {F : Type} [Field F]
    {x : StatedProj (StatedSU m (2 ^ n) F)} (hx : IsUnitaryTransvectionIn m n x)
    (y : StatedProj (StatedSU m (2 ^ n) F)) :
    IsUnitaryTransvectionIn m n (y * x * y⁻¹) := by
  obtain ⟨g, hg, hr⟩ := hx
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨h * g * h⁻¹, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg]
  · have hcoe : (((h * g * h⁻¹ : StatedSU m (2 ^ n) F) : GL (Fin m) F) :
        Matrix (Fin m) (Fin m) F) =
        ((h : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
          ((g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
          (((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [hcoe]
    have hdet : IsUnit (((h : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (h : GL (Fin m) F).isUnit
    have hdet' : IsUnit (((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (h⁻¹ : GL (Fin m) F).isUnit
    have hmul : ((h : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
        (((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hsub : ((h : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
          (((g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) - 1) *
          (((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) =
        ((h : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
            ((g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
            (((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul]
    rw [← hsub, Matrix.mul_assoc,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet']
    exact hr

end CFSG.LocalAnalysis.WeakClosure81
