module

public import CFSG.HardMathSupport.Solomon.Coordinator.I11_2VCore
public import CFSG.HardMathSupport.Solomon.Coordinator.I11_2FullTransport
public import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_2_Bar
public import CFSG.LocalAnalysis.GLTheoremA.PartI.ExcBridge
public import CFSG.LocalAnalysis.GLTheoremA.S6.InputsAlt72
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import CFSG.Shared.HardMathSupport.Timmesfeld.ComponentBalance.I_11_2_Bar
import CFSG.Shared.LocalAnalysis.GLTheoremA.S6.InputsAlt72

public section

namespace CFSG.LocalAnalysis.GLTheoremA.D4XN

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.ComponentBalance
  CFSG.HardMathSupport.Solomon.Coordinator

variable {G : Type} [Group G] [Finite G]

theorem weakExc_of_not_normalizes (T : Tables112) (TL : TableL2) (TT : Tables112Types)
    (TM : Tables112More) {X B L : Subgroup G} (hX : CFSG.Open.IsKGroup ↥X)
    (hB : IsElemAbelian 3 B) (hBX : B ≤ X) (hr : GLATwoLocalRank 3 ↥X ≤ CFSG.Open.pRank 3 B)
    (hL : GLAPComponent 3 X L) (hnL : ¬ B ≤ Subgroup.normalizer (L : Set G)) :
    catalogIs (PSimple 3 L) weakExcIndex := by
  obtain ⟨hQK, hQcore, hBel, hrankQ, hLbar, hnLQ⟩ :=
    cat_bar hX Nat.prime_three (by norm_num) hB hBX hr hL hnL
  obtain ⟨-, -, -, -, -, hcase⟩ :=
    i112v_core T TL TT TM hQK Nat.prime_three (by norm_num) hQcore hBel hrankQ hLbar hnLQ
  have e : PQuot 3 L ≃* ↥(barX 3 X L) := quotEquivBarX Nat.prime_three hL.1 hL.2.1
  have eS : PSimple 3 L ≃* (↥(barX 3 X L) ⧸ Subgroup.center ↥(barX 3 X L)) :=
    QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)
  rcases hcase with ⟨hc1, -, -, hiso⟩ | ⟨hc3, htypes, -⟩
  ·
    have hcen : Subgroup.center ↥(barX 3 X L) = ⊥ := Subgroup.eq_bot_of_card_eq _ hc1
    have eZ : ↥(barX 3 X L) ⧸ Subgroup.center ↥(barX 3 X L) ≃* ↥(barX 3 X L) :=
      (QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot
    exact (catalogIs_congr (eS.trans eZ)).2
      (weakExc_of_isL2TwoPowOdd (isL2TwoPowOdd_of_isLTwoOddPow hiso))
  ·
    have hQL := i116e_isQuasisimple hQcore hLbar
    have hexc : IsExcShape ↥(barX 3 X L) := cat_five_types hQL htypes
    obtain ⟨i, hi, f⟩ := hexc.2
    exact (catalogIs_congr eS).2 ⟨i, Or.inl hi, f⟩

end CFSG.LocalAnalysis.GLTheoremA.D4XN
