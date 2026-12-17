module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicRuEnd
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicRuCover
public import Certificates.Certificate15022
public import Certificates.Certificate15023
public import Certificates.Certificate15024
import Certificates.Kernel.CosetJ.RhoRu
import Certificates.Kernel.CosetJ.Ru

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.Ru

open CFSG.Sporadic.RuSchreier

theorem ru_censusCheck :
    YCensus (ruP.subgroupOf ruP) (Cert.ExcClass ruP ruE0Sub) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := Certificates.certificate15022
  exact census_of_ruCheckR h

theorem sporadicCaseOdd_Ru
    (h32 : AS76b.Lemma32) (h33 : AS76b.Lemma33Three) :
    SporadicCaseOdd .Ru :=
  sporadicCaseOdd_Ru_of_check ru_censusCheck Certificates.certificate15023
    (ruCentralTwoGroupOrderBound_of_checks Certificates.certificate15024 CertificateChecks.KernelCosetJ.Ru.index_le)
    (ruDoubleCoverTwoBLift_of_checks Certificates.certificate15024 CertificateChecks.KernelCosetJ.RhoRu.check CertificateChecks.KernelCosetJ.Ru.index_le) h32 h33

end CFSG.ComponentClassification.RankTwoSporadic.Ru
