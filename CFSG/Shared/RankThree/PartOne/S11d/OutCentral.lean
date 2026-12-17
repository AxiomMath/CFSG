module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.SQT
import CFSG.LocalAnalysis.SectionRank.SubgroupRank
import CFSG.RankThree.PartOne.S11d.OutCentral

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.R8107Shape
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem isCyclic_of_isPGroup_of_pRank_eq_one {L : Subgroup G} (h : CFSG.Open.pRank 3 L = 1)
    {B : Subgroup G} (hBL : B ≤ L) (hB : IsPGroup 3 B) : IsCyclic ↥B :=
  CFSG.RankThree.PartOne.isCyclic_of_pRank_le_one Nat.prime_three (by norm_num) hBL hB
    (((CFSG.SectionRank.pRank_eq_open_pRank_top 3 ↥L).trans
      (CFSG.SectionRank.pRank_eq_pRank_top_subgroup (p := 3) L).symm).trans_le h.le)

end CFSG.LocalAnalysis.UniquenessCase.UC22.R8107Shape
