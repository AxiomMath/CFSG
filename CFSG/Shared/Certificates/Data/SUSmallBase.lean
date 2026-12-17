module

public import Certificates.Data.SUSmallBase
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType.HdRo7SU.Small

public theorem hdRo7SmAAux_smDual_apply {m : ℕ} (w v : SMV m) : smDual w v = smDot w v := by
  simp [smDual, smDot, Finset.sum_apply, smul_eq_mul]

end CFSG.StandardType.HdRo7SU.Small

namespace CFSG.StandardType.HdRo7SU.Small

public lemma hdRo7SmAxis_smDot_smul_left {m : ℕ} (c : ZMod 3) (a v : SMV m) :
    smDot (c • a) v = c * smDot a v := by
  simp only [smDot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CFSG.StandardType.HdRo7SU.Small

namespace CFSG.StandardType.HdRo7SU.Small

public lemma hdRo7SmAxis_smDot_smul_right {m : ℕ} (c : ZMod 3) (a v : SMV m) :
    smDot a (c • v) = c * smDot a v := by
  simp only [smDot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CFSG.StandardType.HdRo7SU.Small

namespace CFSG.StandardType.HdRo7SU.Small

public lemma hdRo7SmAxis_smDot_sub_right {m : ℕ} (a b v : SMV m) :
    smDot a (b - v) = smDot a b - smDot a v := by
  simp only [smDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end CFSG.StandardType.HdRo7SU.Small

namespace CFSG.StandardType.HdRo7SU.Small

public lemma hdRo7SmAxis_smDot_single_right {m : ℕ} (w : SMV m) (i : Fin m) :
    smDot w (Pi.single i 1) = w i := by
  simp only [smDot]
  rw [Finset.sum_eq_single i
    (fun j _ hji => by rw [Pi.single_eq_of_ne hji, mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

end CFSG.StandardType.HdRo7SU.Small
