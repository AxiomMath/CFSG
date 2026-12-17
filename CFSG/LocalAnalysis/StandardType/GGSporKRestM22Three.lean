module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.M22
import Certificates.Kernel.SporCovPerm.M22Glue
public import Certificates.Data.CFSGNative.Mathieu.M22

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Blueprint

theorem sporKRest_cover_M22_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .M22).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv
  exact SporKRestCover.of_mulEquiv e (KD.SporCovPerm.M22.sporKRestCover_three)

end CFSG.StandardType.SporadicShape
