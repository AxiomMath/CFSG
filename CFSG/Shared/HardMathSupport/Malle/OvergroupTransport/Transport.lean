module

public import CFSG.Open.LocalVocabulary
import CFSG.HardMathSupport.Malle.OvergroupTransport.Transport

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pRank_map_subtype {M : Subgroup G} (R : Subgroup ↥M) (p : ℕ) :
    CFSG.Open.pRank p (R.map M.subtype) = CFSG.Open.pRank p R :=
  CFSG.HardMathSupport.Malle.OvergroupTransport.pRank_map_of_injective p M.subtype_injective R

end CFSG.LocalAnalysis.RankThreeUC.S15
