module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Classical
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SuzukiReeTitsComps
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPD4Rank4
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPF4Small
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.Char3Export
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.TriA2Minus
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
public import CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ.OddTop
public import CFSG.RankThree.PartTwo.Sec4.Ronan148LComp
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LieComp.Exc.TriA2Minus


public section

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L

open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.Coordinator.LieComp

theorem noA6At_of_lie {S : Type} [Group S] [Finite S] (hs : IsSimpleGroup S)
    (hna : ∃ a b : S, a * b ≠ b * a) (idx : TauCeti.ValidLieTypeIndex)
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie idx).Group)) (β : MulAut S) (hβ : β ^ 3 = 1) :
    NoA6At β :=
  noA6At_of_data fun J hJ => (LocalAnalysis.GLTheoremA.lieComp_holds S hs hna idx he β hβ J hJ).1

end CFSG.RankThree.PartTwo.Sec4.Ronan148L
