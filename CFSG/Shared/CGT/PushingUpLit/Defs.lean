module

public import CFSG.CGT.PushingUpLit.Defs
public import CFSG.Quasithin.Background.Basic
import CFSG.Quasithin.Background.BlueprintB2Bridge

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.CGT.PushingUpLit
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem jIn_eq_thompsonJ (K : Subgroup G) : jIn K = thompsonJ K :=
  CFSG.Quasithin.elemThompson_map_subtype_eq_thompsonJ K

end CFSG.CGT.PushingUpLit.CGT6
