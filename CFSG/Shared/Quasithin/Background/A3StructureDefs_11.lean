module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Adapters.StatedClassicalUnitaryOrders

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.Open
open CFSG.Quasithin
variable {X : Type} [Group X]

public theorem card_U37 (h : IsPSU 3 7 1 X) : Nat.card X = 5663616 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psu_three_seven h

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.Quasithin.Vol2.Ch10.A312C
open CFSG.Open
open CFSG.Quasithin
variable {Y : Type} [Group Y]

public theorem card_u35 (h : IsPSU 3 5 1 Y) : Nat.card Y = 126000 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psu_three_five h

end CFSG.Quasithin.Vol2.Ch10.A312C

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS

public theorem card_of_isPSU_three_two_two {Y : Type} [Group Y] (h : IsPSU 3 2 2 Y) :
    Nat.card Y = 62400 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psu_three_four h

end CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS

namespace CFSG.Quasithin.Vol2.Ch11.SecA

public theorem card_of_isPSU_three {X : Type} [Group X] (hX : IsPSU 3 3 1 X) : Nat.card X = 6048 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psu_three_three hX

end CFSG.Quasithin.Vol2.Ch11.SecA
