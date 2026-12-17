module

public import CFSG.Open.GeneralizedFittingSelfCentralizingMilestoneDefs
import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting

namespace CFSG.Quasithin.G11.SzG11S.B5b
open CFSG.Open

public theorem fstar_normal (Y : Type*) [Group Y] : (genFittingFStar Y).Normal :=
  CFSG.ComponentClassification.GeneralizedFitting.normal Y

end CFSG.Quasithin.G11.SzG11S.B5b
