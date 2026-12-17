module

public import CFSG.LocalAnalysis.SeitzReduction.SporadicRefineSLFour
public import CFSG.Sporadic.Bridge.Converse
public import CFSG.Milestones.FAM_M_finiteness
public import CFSG.Milestones.FAM_M_simplicity

public section

set_option linter.unusedSectionVars false

namespace CFSG.SeitzReduction.SporadicRefine

section Main


theorem sporadicFixedSLFourInput : LinearPilot.SporadicFixedSLFourInput :=
  sporadicFixedSLFourInput_of_simple fun S _ _ hsp =>
    (Sporadic.Bridge.finite_simple_of_sporadicRep CFSG.Milestones.fam_m_finiteness
      CFSG.Milestones.fam_m_simplicity S hsp).2

end Main

end CFSG.SeitzReduction.SporadicRefine
