module

public import CFSG.RankThree.PartTwo.KFacts.KP4Data
public import CFSG.Sporadic.Schreier.MathieuOddCoreM22OuterData
public meta import CFSG.RankThree.PartTwo.KFacts.KP4Data
public import CFSG.RankThree.PartTwo.KFacts.KP4AutCheckInputs
public import Certificates.Certificate8164

public section

namespace CFSG.RankThree.PartTwo.KFacts.KP4

open CFSG.ComponentClassification.WittDesign

theorem ofTab_deltaTab : ∀ p, ofTab deltaTab p = CFSG.Sporadic.Schreier.m22Delta p := by
  decide +kernel

end CFSG.RankThree.PartTwo.KFacts.KP4
