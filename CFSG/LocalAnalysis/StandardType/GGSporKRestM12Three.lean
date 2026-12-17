module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.M12
import Certificates.Kernel.SporCovPerm.M12Glue
public import Certificates.Data.CFSGNative.Mathieu.M12

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Blueprint

theorem sporKRest_cover_M12_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .M12).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M12.nonempty_mulEquiv
  exact SporKRestCover.of_mulEquiv e (KD.SporCovPerm.M12.sporKRestCover_three)

end CFSG.StandardType.SporadicShape
