module

public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.F4.LAData
public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Defs

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.F4Even
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectF4
set_option linter.unusedSectionVars false

public theorem mem_deg1Roots {β : Fin Tag.F4.rank → ℤ} (h : β ∈ Deg1 Tag.F4) :
    β ∈ DetectF4.deg1Roots := by
  have := DetectF4.deg_one_roots β (mem_rootFinset.2 h.1) h.2
  unfold DetectF4.deg1Roots
  rcases this with h | h
  · exact List.mem_append_left _ h.1
  · exact List.mem_append_right _ h.1

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.F4Even
