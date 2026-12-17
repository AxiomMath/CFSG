module

public import CFSG.Quasithin.Background.TwoReduced
public import CFSG.Quasithin.H13.NQSetupDefs
import CFSG.Quasithin.Background.BlueprintB2Bridge

namespace CFSG.Quasithin.H13.NQCore
open Subgroup
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem isTwoReducedIn_qtnqVc (M : Subgroup G) : IsTwoReducedIn M (qtnqVc M) := by
  refine isTwoReducedIn_iff_isPrimeReduced_subgroupOf.2 ⟨map_subtype_le _, ?_⟩
  have hsub : (qtnqVc M).subgroupOf M = primeReducedAggregate (↥M) 2 :=
    comap_map_eq_self_of_injective M.subtype_injective _
  rw [hsub]
  exact isPrimeReduced_primeReducedAggregate 2

end CFSG.Quasithin.H13.NQCore
