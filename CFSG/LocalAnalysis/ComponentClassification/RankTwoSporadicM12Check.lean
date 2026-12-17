module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicM12End
public import Certificates.Certificate15015
public import Certificates.Certificate15016
public import Certificates.Certificate15017

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.M12

open CFSG.ComponentClassification.Asc76 CFSG.ComponentClassification.AschbacherTheorem3

theorem sporadicCaseOdd_M12
    (h3L : Asc76Theorem3Large) (h22 : Asc76Lemma22) (h4' : Asc76Theorem4) :
    SporadicCaseOdd .M12 := by
  obtain ⟨_, _, _, _, _, _, hc⟩ := Certificates.certificate15015
  exact sporadicCaseOdd_M12_of_check hc Certificates.certificate15016 Certificates.certificate15017 h3L h22 h4'

end CFSG.ComponentClassification.RankTwoSporadic.M12
