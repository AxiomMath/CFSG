module

public import CFSG.RankThree.PartOne.KC.OrthogonalKernelSectorRigidityTransvection
import CFSG.RankThree.PartTwo.Census.CommonUnipotent

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open Module
open CFSG.RankThree.PartOne.KCOrthogonal

public theorem orthU_transvectionUnit_pow_ringChar {K E W : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup W] [Module E W] (φ : W →ₗ[E] E) (w : W) (hφ : φ w = 0) :
    transvectionUnit φ w hφ ^ ringChar K = 1 := by
  have h0 : ((ringChar K : ℕ) : E) = 0 := by
    rw [← map_natCast (algebraMap K E), ringChar.Nat.cast_ringChar, map_zero]
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  change (1 + φ.smulRight w) ^ ringChar K = 1
  rw [CFSG.RankThree.PartTwo.Census.one_add_pow_of_mul_self_eq_zero (smulRight_mul_self φ w hφ),
    ← Nat.cast_smul_eq_nsmul E, h0, zero_smul, add_zero]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
