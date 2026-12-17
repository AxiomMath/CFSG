module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.RankThree.PartOne.S9.Defs

namespace CFSG.AGLEmbedding.LocalCGT
open CFSG.QuasithinUnique
open CFSG.RankThree.PartOne
variable {G : Type} [Group G]

public theorem isSylowOf_of_isSylowTwoOf {T X : Subgroup G} (h : IsSylowTwoOf T X) :
    IsSylowOf 2 T X :=
  h

end CFSG.AGLEmbedding.LocalCGT
