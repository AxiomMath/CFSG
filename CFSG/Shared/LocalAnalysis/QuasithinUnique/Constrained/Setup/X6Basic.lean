module

public import CFSG.LieType.Ree.LocalBlockSylowAction
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X6Basic

namespace CFSG.LocalAnalysis.GLTheoremA.HDesc
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem card_reeLocalParabolic (j : Fin F4.fixedOrbitCount) :
    Nat.card (F4.reeLocalParabolic K a j) = Nat.card (F4.reeFixedBorel K a) *
      (Nat.card (F4.reeFixedOrbitUnipotent K a j) + 1) := by
  have hfin : Finite (ModGL F4.tag K) := finite_modGL
  have hBP : F4.reeFixedBorel K a ≤ F4.reeLocalParabolic K a j :=
    reeFixedBorel_le_reeGamma_inf_parabolicSubgroup _
  have hidx : (F4.reeFixedBorel K a).relIndex (F4.reeLocalParabolic K a j) =
      Nat.card (F4.reeFixedOrbitUnipotent K a j) + 1 := by
    rw [← CFSG.QuasithinUnique.Setup.X6.ncard_image_coset_eq_relIndex]
    change (F4.reeLocalCosets K a j).ncard = _
    rw [ncard_reeLocalCosets]
  have h := Subgroup.relIndex_mul_card (F4.reeFixedBorel K a) (F4.reeLocalParabolic K a j)
  rw [inf_eq_left.2 hBP, hidx] at h
  rw [mul_comm]
  exact h.symm

end CFSG.LocalAnalysis.GLTheoremA.HDesc
