module

public import CFSG.Monster.CodeAut.BridgeData
public import CFSG.Monster.VisCert.FrameData

namespace CFSG.Monster.VisQuot
open CFSG.Monster
open CFSG.Monster.Code
open CFSG.Monster.VisCert

public theorem pA_eq : pA = bridgePA :=
  Equiv.ext fun i => Fin.ext ((pA_image i).trans (bridgePA_image i).symm)

end CFSG.Monster.VisQuot

namespace CFSG.Monster.VisQuot
open CFSG.Monster
open CFSG.Monster.Code
open CFSG.Monster.VisCert

public theorem pB_eq : pB = bridgePB :=
  Equiv.ext fun i => Fin.ext ((pB_image i).trans (bridgePB_image i).symm)

end CFSG.Monster.VisQuot
