module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.Interfaces
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.TopFinal
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1J4OutFinal

namespace CFSG.Quasithin.R3c20
open CFSG.QuasithinUnique

public theorem minParabolicBlocks_holds
    : MinParabolicBlocks :=
  Setup.Top.minParabolicBlocks_final Setup.X1.sporadicExclusion_J4_proved

end CFSG.Quasithin.R3c20
