module

public import CFSG.LocalAnalysis.StandardType.GGExcTwoCompList
public import CFSG.LocalAnalysis.StandardType.GGSixE6A24Centre
public import CFSG.LocalAnalysis.StandardType.Marking

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

theorem ggE6TwoCenterBot_holds :
    GGE6TwoCenterBot := by
  intro K _ _ hperf hlab
  exact ggSixE6A24_center_eq_bot K hperf (HalfFusE6.lieModel_of_hasLabel_E6 hlab)

end CFSG.StandardType

end
