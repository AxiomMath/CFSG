module

public import CFSG.LieType.Ree.Intertwiner
import CFSG.GH74.GLS.Stage2.Signalizer.Odd87G2ThreeRep

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Ree
open CFSG.GH74.GLS.Stage2.Signalizer.Odd87.G2ThreeCert

public theorem pow_exponent (i : Fin Tag.G2.rank) (c : ZMod 3) : c ^ ReeTag.G2.exponent i = c := by
  rcases fin_rank_cases i with rfl | rfl <;> revert c <;> decide

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
