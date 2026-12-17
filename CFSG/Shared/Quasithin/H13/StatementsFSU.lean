module

public import CFSG.Quasithin.Background.TwoReduced
public import CFSG.Quasithin.H13.StatementsFSU
import CFSG.Quasithin.Background.BlueprintB2Bridge

namespace CFSG.Quasithin.H13.A7
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_reducedAggregate_of_isTwoReducedIn {X V : Subgroup G} (h : IsTwoReducedIn X V) :
    V ≤ reducedAggregate X := by
  obtain ⟨hVX, hred⟩ := isTwoReducedIn_iff_isPrimeReduced_subgroupOf.mp h
  calc V = (V.subgroupOf X).map X.subtype := (Subgroup.map_subgroupOf_eq_of_le hVX).symm
    _ ≤ (primeReducedAggregate ↥X 2).map X.subtype :=
      Subgroup.map_mono (le_primeReducedAggregate hred)

end CFSG.Quasithin.H13.A7
