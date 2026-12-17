module

public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
public import CFSG.RankThree.PartOne.CTP.SeitzField

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU

public theorem fixedSubgroup_eq_fixSubgroup {G : Type} [Group G] (α : MulAut G) :
    CFSG.RankThree.PartOne.CTP.fixedSubgroup α = fixSubgroup α :=
  Subgroup.ext fun _ => Iff.rfl

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU
