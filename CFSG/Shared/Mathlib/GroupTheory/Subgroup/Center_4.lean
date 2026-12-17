module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs

namespace CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent
variable {K : Type} [Group K]

public theorem centralizer_conj_range_eq_bot (hZ : Subgroup.center K = ⊥) :
    Subgroup.centralizer ((MulAut.conj : K →* MulAut K).range : Set (MulAut K)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  ext k
  have h := Subgroup.mem_centralizer_iff.mp hσ (MulAut.conj k) ⟨k, rfl⟩
  have h2 : MulAut.conj (σ k) = MulAut.conj k := by
    rw [StandardType.conj_apply_mulAut, ← h, mul_inv_cancel_right]
  simpa using conj_inj_of_center_bot hZ h2

end CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent
