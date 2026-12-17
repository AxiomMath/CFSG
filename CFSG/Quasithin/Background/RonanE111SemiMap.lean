module

public import CFSG.Quasithin.Background.RonanE111Semi

public section

namespace CFSG.Quasithin.RonanE111

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.A1b
open scoped commutatorElement

theorem SemisimpleMod.map_subtype {G : Type} [Group G] (U : Subgroup G) {T D Y : Subgroup ↥U}
    {𝒟 : Set (Subgroup ↥U)} (h : SemisimpleMod T D Y 𝒟) :
    SemisimpleMod (T.map U.subtype) (D.map U.subtype) (Y.map U.subtype)
      ((fun L : Subgroup ↥U => L.map U.subtype) '' 𝒟) :=
  SemisimpleMod.map_of_injective U.subtype U.subtype_injective h

end CFSG.Quasithin.RonanE111
