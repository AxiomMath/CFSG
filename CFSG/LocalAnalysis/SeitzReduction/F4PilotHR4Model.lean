module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LieType.Ree.FixedSubgroupData
public import CFSG.LieType.Ree.ReeHolds

public section

namespace CFSG.SeitzReduction.F4Pilot

open Subgroup CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
open scoped commutatorElement

section Ree

variable {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

end Ree

end CFSG.SeitzReduction.F4Pilot
