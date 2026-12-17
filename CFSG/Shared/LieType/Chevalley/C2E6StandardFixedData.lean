module

public import CFSG.LieType.Chevalley.C2E6StandardFixedData
import CFSG.LieType.Chevalley.GraphFixedCenterTrivial

namespace CFSG.Monster.Existence
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Chevalley.C2E6Overlap
open CFSG.LieType.Chevalley.C2E6Std

public theorem center_stdGroup_eq_bot :
    Subgroup.center ↥stdGroup = ⊥ :=
  center_graphFixedRootGroup_eq_bot (t := TwistTag.E6) C2E6Std.barHom_bijective.2

end CFSG.Monster.Existence
