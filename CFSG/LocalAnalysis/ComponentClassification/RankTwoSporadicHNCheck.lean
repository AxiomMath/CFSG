module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicHN
public import Certificates.Certificate15020
public import Certificates.Certificate15021

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.HN

theorem sporadicCaseOdd_HN
    (h32 : AS76b.Lemma32) (h33 : AS76b.Lemma33Three) :
    SporadicCaseOdd .HN :=
  sporadicCaseOdd_HN_of_check CertificateChecks.KernelSporSch.HNPt15020.hn_t4_ok Certificates.certificate15021 h32 h33

end CFSG.ComponentClassification.RankTwoSporadic.HN
