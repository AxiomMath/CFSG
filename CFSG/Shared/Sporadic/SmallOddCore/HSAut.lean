module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Sporadic.SmallOddCore.HSAut

namespace CFSG.RankThree.PartTwo.Sec4
open CFSG
open CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)

public theorem card_outer_HS : Nat.card (Outer NativeSporadic.HS) ≤ 2 :=
  CFSG.Sporadic.Schreier.outer_card_le_of_equiv CFSG.Sporadic.SmallOddCore.hs_outer_card_le
    CFSG.Sporadic.Schreier.hsPermEquiv

end CFSG.RankThree.PartTwo.Sec4
