module

public import CFSG.RankThree.PartOne.CTP.FusionSound
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
public import Certificates.Certificate14955
public import Certificates.Certificate14956

public section

namespace CFSG.RankThree.PartOne.CTP

open CFSG.SectionRank CFSG.SectionRank.Native CFSG.RankThree.PartOne.CTP.Fus CFSG.Blueprint

theorem fusionGenerationOf_J2 :
    FusionGenerationOf NativeSporadic.J2 5 :=
  fusionGenerationOf_of_check (specP 5 14) (D := j2Fus) Nat.prime_five Certificates.certificate14955

theorem fusionGenerationOf_He :
    FusionGenerationOf NativeSporadic.He 5 :=
  fusionGenerationOf_of_check (specP 7 50) (D := heFus) Nat.prime_five Certificates.certificate14956

end CFSG.RankThree.PartOne.CTP
