module

public import CFSG.Milestones.ASVolI.F4Reductions
import CFSG.Milestones.ASVolI.F4Native

namespace CFSG.ASVolI

public theorem burnsideF4k_facts46All
    (h46 : F_4_6) : burnsideF4b_Facts46All :=
  burnsideF4b_Facts46All_of_F46 h46 (burnsideF4b_parabolics_of_compat ChF.nativeChartCompatibility)

end CFSG.ASVolI
