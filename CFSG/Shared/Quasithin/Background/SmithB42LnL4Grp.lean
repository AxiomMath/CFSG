module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData
public import CFSG.Quasithin.Background.SmithB42LnL4Grp

namespace CFSG.Quasithin.H13.L32A.C.Lin
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem x4_mem_uni (s : Fin 3) : B42Ln.x4 s ∈ unitriangular 4 (ZMod 2) :=
  ⟨fun i j hij => ((B42Ln.isUp4_xM4 s) i j).1 hij, fun i => ((B42Ln.isUp4_xM4 s) i i).2 rfl⟩

end CFSG.Quasithin.H13.L32A.C.Lin
