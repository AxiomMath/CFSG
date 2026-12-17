module

public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Frame
public import CFSG.RankThree.E6.CoxeterSquareEisensteinLines

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PlaneCyclic
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped MatrixGroups
open CFSG.RankThree.E6
set_option linter.unusedSectionVars false

public theorem e6Six_S₂_eq :
    (TwClass.e6Six.S₂ : Set (Fin Tag.E6.rank → ℤ)) = parabolicRoots Tag.E6 supportA2A2 := by
  ext α
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have h : ∀ i : Fin Tag.E6.rank, i.val ∈ TwClass.e6Six.J₂ ↔
      (i = e6Index 0 ∨ i = e6Index 2 ∨ i = e6Index 4 ∨ i = e6Index 5) := by decide
  exact imp_congr_left (not_congr ((h i).trans (mem_supportA2A2 i).symm))

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PlaneCyclic
