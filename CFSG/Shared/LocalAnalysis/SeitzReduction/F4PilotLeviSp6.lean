module

public import CFSG.LocalAnalysis.SeitzReduction.F4PilotLeviSp6
public import CFSG.LocalAnalysis.SeitzReduction.F4PilotRoots

namespace CFSG.SeitzReduction.F4Pilot

public theorem C3Set_eq_c3LeviRoots : C3Set = c3LeviRoots :=
  Set.ext fun _ => mem_C3Set_iff

end CFSG.SeitzReduction.F4Pilot
