module

public import CFSG.Open.StandardComponentRecognitionMilestoneDefs
import CFSG.LocalAnalysis.ComponentClassification.StandardSubgroupAPI

namespace CFSG.OddStandard
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem exists_involution_of_standard (hL : standardComponentIsStandard L) :
    ∃ t : G, t ∈ centralizer (L : Set G) ∧ orderOf t = 2 :=
  hL.exists_involution_centralizer

end CFSG.OddStandard
