module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.AutExt.Basic
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.AutExt.XGlue

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section4

section Cert


theorem autExtOpen_holds : AutExtOpen :=
  ⟨CFSG.EvenSporadicStandard.HNRecog.Section4.xInnerFacts_of_check, CFSG.EvenSporadicStandard.HNRecog.Section4.xCentFacts_of_check⟩

end Cert

end CFSG.EvenSporadicStandard.HNRecog.Section4
