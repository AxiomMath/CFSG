module

public import CFSG.Open.AschbacherComponentTypeTheorem5MilestoneDefs

namespace CFSG.ComponentClassification.AS76b.Lemma22Full
open Subgroup
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem core_le (D : Subgroup G) : aschbacherThm5Core D ≤ D :=
  map_subtype_le _

end CFSG.ComponentClassification.AS76b.Lemma22Full
