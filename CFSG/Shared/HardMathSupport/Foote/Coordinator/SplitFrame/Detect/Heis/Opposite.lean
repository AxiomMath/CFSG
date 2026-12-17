module

public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Frame
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Opposite

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.CoordsAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
open CFSG.LieType.Steinberg.Adjoint
set_option linter.unusedSectionVars false

public theorem neg_highRoot_mem_S₁ (c : TwClass) : -highRoot c.tag ∈ c.S₁ :=
  ⟨isRoot_neg_highRoot _, fun _ hα => by
    rw [Timmesfeld.CrossChar.iform_neg_fst, TwBasicAux.iform_highRoot_eq_zero c hα, neg_zero]⟩

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.CoordsAux
