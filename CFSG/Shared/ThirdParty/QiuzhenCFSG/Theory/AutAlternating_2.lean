module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.HardMathSupport.Timmesfeld.Balance.Alt.AutSix
import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C.NineSixKFact

public theorem card_mulAut_alt_six_dvd :
    Nat.card (MulAut (alternatingGroup (Fin 6))) ∣ 1440 := by
  obtain ⟨hfin, hle⟩ :=
    CFSG.HardMathSupport.Timmesfeld.Balance.Alt.finite_and_card_mulAut_alternatingGroup_six_le
  have hpos : 0 < Nat.card (MulAut (alternatingGroup (Fin 6))) := Nat.card_pos
  have hinj := CFSG.GroupTheory.AutAlternating.conjNormal_injective_alternatingGroup 6 (by norm_num)
  have h720 : 720 ∣ Nat.card (MulAut (alternatingGroup (Fin 6))) := by
    have h := Subgroup.card_subgroup_dvd_card
      (MonoidHom.range (MulAut.conjNormal (H := alternatingGroup (Fin 6))))
    rwa [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_perm, Nat.card_fin,
      show Nat.factorial 6 = 720 by decide] at h
  obtain ⟨k, hk⟩ := h720
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩

end CFSG.LocalAnalysis.RankThreeUC.AGL81C.NineSixKFact
