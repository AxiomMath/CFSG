module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.GLTheoremB.UniqStatements
import CFSG.LocalAnalysis.GLTheoremB.BaseCase
import CFSG.LocalAnalysis.SectionRank.SQT

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem ia_three_le_pRank_sub_one {B : Subgroup G} (hS : GLStanding G 4 3)
    (hB : IsBOneMax 3 B) : 3 ≤ CFSG.pRank 3 ↥B - 1 := by
  have := CFSG.SectionRank.le_pRank hS.prime.one_lt le_rfl hB.1.1 (hS.card_eq hB)
  have := open_pRank_le_pRank hS.prime.one_lt B
  omega

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
