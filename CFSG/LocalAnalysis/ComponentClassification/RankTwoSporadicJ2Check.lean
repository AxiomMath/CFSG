module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicJ2End
public import Certificates.Certificate15006
public import Certificates.Certificate15007
public import Certificates.Certificate15008

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.J2End

theorem sporadicCaseOdd_J2
    (h32 : AS76b.Lemma32) (h33 : AS76b.Lemma33Three) :
    SporadicCaseOdd .J2 := by
  obtain ⟨_, _, _, _, _, hII⟩ := Certificates.certificate15006
  obtain ⟨_, _, _, _, _, _, hX⟩ := Certificates.certificate15007
  exact sporadicCaseOdd_J2_of_check hII hX Certificates.certificate15008 h32 h33

end CFSG.ComponentClassification.RankTwoSporadic.J2End
