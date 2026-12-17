module

public import CFSG.HardMathSupport.Solomon.Coordinator.GFR2FamSpor
public import CFSG.HardMathSupport.Solomon.Proving.SporadicP2Table
public import CFSG.Milestones.FAM_M_finiteness
public import CFSG.Milestones.FAM_M_simplicity
import CFSG.Shared.Sporadic.Bridge.BBound

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator


theorem sporadicOrdersTable_holds : SporadicOrdersTable := fun s =>
  (Nat.card_congr (RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group s).some.toEquiv).symm.trans
    (CFSG.AGLEmbedding.card_carrier_eq_sporOrd CFSG.Milestones.fam_m_finiteness s)

theorem sporadicP2Table_holds : SporadicP2Table :=
  CFSG.HardMathSupport.Solomon.Proving.sporadicP2Table_of_orders sporadicOrdersTable_holds

end CFSG.HardMathSupport.Solomon.Coordinator
