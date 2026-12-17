module

public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
public import CFSG.LocalAnalysis.StandardType.GGFixSub

namespace CFSG.StandardType

public theorem ggK1Abu_fixSub_eq_fixSubgroup {X : Type*} [Group X] (α : MulAut X) :
    ggFixSub α = CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup α := by
  ext g
  rw [mem_ggFixSub, CFSG.HardMathSupport.Solomon.Coordinator.mem_fixSubgroup]

end CFSG.StandardType
