module

public import CFSG.LieType.Chevalley.FoldedWeylData
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.LeviAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem card_orbit_two' :
    (TwistTag.E6.orbit (2 : Fin TwistTag.E6.foldedTag.rank)).card = 1 := by
  decide

end CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.LeviAux

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.LeviAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem card_orbit_one' :
    (TwistTag.E6.orbit (1 : Fin TwistTag.E6.foldedTag.rank)).card = 2 := by
  decide

end CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.LeviAux

namespace CFSG.StandardType.GGFinModel.G5
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public lemma g5_e6_orbitWord_two :
    TwistTag.E6.orbitWord (2 : Fin TwistTag.E6.foldedTag.rank) = [3] := by decide

end CFSG.StandardType.GGFinModel.G5

namespace CFSG.StandardType.GGFinModel.G5
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public lemma g5_e6_orbitWord_one :
    TwistTag.E6.orbitWord (1 : Fin TwistTag.E6.foldedTag.rank) = [2, 4] := by decide

end CFSG.StandardType.GGFinModel.G5

namespace CFSG.StandardType
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem twE6Odd_orbitWord_zero :
    TwistTag.E6.orbitWord (0 : Fin TwistTag.E6.foldedTag.rank) = [0, 5] := by decide

end CFSG.StandardType
