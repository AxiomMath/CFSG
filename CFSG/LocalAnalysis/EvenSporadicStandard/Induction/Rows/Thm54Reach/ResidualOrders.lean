module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.Thm54Reach.ArithSpor
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.Thm54Reach.ArithResidual
public import CFSG.Blueprint.EvenStandardExact
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafInputs
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafBasic

public section

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.Assembly.LowTwoRank
  CFSG.ComponentClassification.CatLeaf
open CFSG.ComponentClassification.GSThmB.QPUSpor (sporOrder)

theorem not_evenStandardResidual_of_thm54Order (hO : LieOrderFormulasInput)
    (hcard : ∀ s : TauCeti.SporadicName, Nat.card (Carrier s) = sporOrder s)
    {L : Type} [Group L] (hc : Thm54Order (Nat.card (L ⧸ Subgroup.center L))) :
    ¬ Recognition.Exact.EvenStandardResidual L := by
  intro h
  unfold Recognition.Exact.EvenStandardResidual at h
  obtain ⟨-, hA | hB | hC | hD⟩ := h
  ·
    unfold Recognition.Exact.ResidualA CFSG.Blueprint.NativeSporadic.SporadicRep at hA
    obtain ⟨⟨s, ⟨e⟩⟩, -⟩ := hA
    exact Thm54Order.ne_sporOrder hc s ((Nat.card_congr e.toEquiv).trans (hcard s))
  ·
    unfold Recognition.Exact.ResidualB at hB
    obtain ⟨-, hG2 | hF4 | hE6⟩ := hB
    · exact (Thm54Order.ne_residual hc).1 (card_g2_four hO hG2)
    · exact (Thm54Order.ne_residual hc).2.1 (card_f4_two hO hF4)
    · exact (Thm54Order.ne_residual hc).2.2.1 (card_twistedE6_two hO hE6)
  ·
    unfold Recognition.Exact.ResidualC at hC
    rcases hC with hSp6 | hU6 | hO8
    · exact (Thm54Order.ne_residual hc).2.2.2.1 (OddStandard.HigherRank.YamadaG23.y6f4a_card_psp_three_two hO hSp6)
    · exact (Thm54Order.ne_residual hc).2.2.2.2.1 (card_psu_six_two hO hU6)
    · exact (Thm54Order.ne_residual hc).2.2.2.2.2.1 (card_pomegaPlus_eight_two hO hO8)
  ·
    unfold Recognition.Exact.ResidualD at hD
    obtain ⟨hz, hL⟩ := hD
    have hq : Nat.card (L ⧸ Subgroup.center L) = Nat.card L := by
      rw [hz]
      exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
    exact (Thm54Order.ne_residual hc).2.2.2.2.2.2
      (hq.trans (card_pomegaMinus_eight_two hO hL))

end CFSG.EvenSporadicStandard.Induction.Thm54Reach
