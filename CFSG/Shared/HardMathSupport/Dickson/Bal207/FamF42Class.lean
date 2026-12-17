module

public import CFSG.HardMathSupport.Dickson.Bal207.FamF42Class

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.I2610
open CFSG.Open
open CFSG.HardMathSupport.Dickson.Bal207
open CFSG.HardMathSupport.Dickson.Bal207.FamF42
open scoped commutatorElement

public theorem card_of_f42CompType {Q : Type} [Group Q] (h : F42CompType Q) :
    Nat.card Q = 1451520 := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := h
  have : CharP F 2 :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two
      (le_refl 1) (by rw [hF]; norm_num)
  have hZ := RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple.center_statedSp_eq_bot (K := F) 3
  rw [Nat.card_congr e.toEquiv, hZ]
  rw [show Nat.card (StatedSp 3 F ⧸ (⊥ : Subgroup (StatedSp 3 F))) =
      Nat.card (StatedSp 3 F) from Nat.card_congr QuotientGroup.quotientBot.toEquiv]
  rw [CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp, hF]
  decide

end CFSG.LocalAnalysis.GLTheoremA.CatB.I2610
