module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.Thm54Reach.CTEvenResidual
public import CFSG.Milestones.CT_even_standard_residual_reduction
import CFSG.Yardstones.M41b0c98b3153.MilestoneProof

public section

namespace CFSG.EvenSporadicStandard.Induction

theorem ctEvenResidualStatement_of_milestone :
    CTEvenResidualStatement :=
  fun G _ _ _ hnonab hK L hL hcore S hS htype hexc =>
    Yardstones.M41b0c98b3153.ct_even_standard_residual_reduction_of_goals G hnonab hK L hL hcore S hS htype hexc

end CFSG.EvenSporadicStandard.Induction
