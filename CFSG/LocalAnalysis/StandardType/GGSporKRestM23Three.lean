module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.M23Surj
import Certificates.Kernel.SporCovPerm.M23Glue

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Blueprint

theorem sporKRest_cover_M23_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .M23).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M23.nonempty_mulEquiv
  exact SporKRestCover.of_mulEquiv e (KD.SporCovPerm.M23.sporKRestCover_three)

end CFSG.StandardType.SporadicShape
