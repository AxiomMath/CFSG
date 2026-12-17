module

public import CFSG.Quasithin.Background.TwoReduced
public import CFSG.Quasithin.H13.StatementsFSU
import CFSG.Quasithin.Background.A4Reduced
import CFSG.Quasithin.Background.BlueprintB2Bridge

namespace CFSG.Quasithin.H13.NQBlock
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem isTwoReducedIn_reducedAggregate (H : Subgroup G) :
    IsTwoReducedIn H (reducedAggregate H) := by
  have h := A4.isTwoReducedIn_twoReducedJoin H
  rwa [← primeReducedAggregate_map_subtype_eq_twoReducedJoin] at h

end CFSG.Quasithin.H13.NQBlock
