module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.GH74.GLS.IVK.Defs
import CFSG.GH74.GLS.IVK.L2.Transport

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour

public theorem center_eq_bot_of_mulEquiv_l2 {K : Type} [Group K] {F : Type} [Field F] [Finite F]
    (e : K ≃* CFSG.GH74.GLS.IVK.L2 F) : Subgroup.center K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  have h1 : MulAut.conj z = MulAut.conj (1 : K) := by
    ext x
    rw [MulAut.conj_apply, MulAut.conj_apply, one_mul, inv_one, mul_one,
      ← Subgroup.mem_center_iff.1 hz x, mul_assoc, mul_inv_cancel, mul_one]
  exact CFSG.GH74.GLS.IVK.conj_injective_of_L2 e h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
