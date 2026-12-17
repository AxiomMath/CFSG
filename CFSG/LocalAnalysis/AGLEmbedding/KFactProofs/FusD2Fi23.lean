module

public import CFSG.RankThree.PartOne.CTP.FusionSound
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import Certificates.Certificate9585

public section

namespace CFSG.AGLEmbedding

open CFSG.RankThree.PartOne.CTP CFSG.RankThree.PartOne.CTP.Fus CFSG.SectionRank
open CFSG.SectionRank.Native CFSG.Blueprint

theorem fusionGenerationOf_Fi23_five :
    FusionGenerationOf NativeSporadic.Fi23 5 :=
  fusionGenerationOf_of_check (spec3 253) (D := fusD2Fi23) Nat.prime_five Certificates.certificate9585

end CFSG.AGLEmbedding
