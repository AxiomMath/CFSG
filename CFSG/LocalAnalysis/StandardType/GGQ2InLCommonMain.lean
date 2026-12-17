
module


public import Certificates.Data.CFSGNative.ExcCensus.Core
import Certificates.Kernel.ExcExt.InLNbrAll
public import CFSG.LocalAnalysis.StandardType.GGQ2CensusFrameAut
public import CFSG.LocalAnalysis.StandardType.GGQ2ExcRaw

public section

namespace CFSG.StandardType.GGQ2Frame

namespace ExcRaw

variable {m : Fin 6} {T : Chk.Tabs}

theorem inLCommonCases_excRaw_four :
    InLCommonCases (excRaw 4) :=
  (inLCommonCases_iff_forall _).mpr ExcExtK.inLCommonCasesVx4

end ExcRaw

end CFSG.StandardType.GGQ2Frame

end
