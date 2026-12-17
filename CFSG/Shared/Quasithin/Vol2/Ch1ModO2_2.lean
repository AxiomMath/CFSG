module

public import CFSG.Quasithin.Vol2.Ch1ModO2
import CFSG.Quasithin.Background.B6Sections

namespace CFSG.Quasithin.P134
open CFSG.Quasithin
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {S : Subgroup G} (hS : IsSylowTwoOf S H)

omit [Finite G] in
public theorem sylow_bar (hS : IsSylowTwoOf S H) : IsSylowTwoOf (modO2Image H S) ⊤ :=
  isSylowTwoOf_top_map_of_surjective (isSylowTwoOf_top_subgroupOf hS)
    (QuotientGroup.mk' (CFSG.pCore 2 ↥H)) (QuotientGroup.mk'_surjective _)

end CFSG.Quasithin.P134
