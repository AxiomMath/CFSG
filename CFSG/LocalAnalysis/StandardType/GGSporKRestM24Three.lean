module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.M24Surj
import Certificates.Kernel.SporCovPerm.M24Glue

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Blueprint

theorem sporKRest_cover_M24_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .M24).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M24.nonempty_mulEquiv
  exact SporKRestCover.of_mulEquiv e (KD.SporCovPerm.M24.sporKRestCover_three)

end CFSG.StandardType.SporadicShape
