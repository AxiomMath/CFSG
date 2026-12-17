module

public import CFSG.LocalAnalysis.StandardType.GGResDepAFive
public import CFSG.LocalAnalysis.StandardType.GGDepACells55
import Certificates.Kernel.DAK.G510
import Certificates.Kernel.DAK.G77

public section

namespace CFSG.StandardType

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem ggResDepAFiveInput_of_cells
    (hKG : GGReflClassLargeInput') (hOrb : GGResCentBoundInput)
    (hFix : GGTBFixInput) (hFixK : GGTBFixNbrInput) : GGResDepAFiveInput :=
  ggResDepAFiveInput_of_inputs hKG hOrb hFix hFixK ggDepA_cells_5_5 KD.DAK77.cells
    KD.DAK510.cells

end CFSG.StandardType
