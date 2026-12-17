module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Adapters.StatedClassicalSmallOrders

namespace CFSG.Quasithin.Vol2.Ch11.SecA.C10KH

public theorem three_dvd_card_of_isPSL {Y : Type} [Group Y] {m : ℕ} (h : IsPSL 2 2 m Y) :
    3 ∣ Nat.card Y :=
  CFSG.Open.StatedAPI.three_dvd_card_of_statedClassicalModel_psl_two_two h

end CFSG.Quasithin.Vol2.Ch11.SecA.C10KH

namespace CFSG.Quasithin.S146zX

public theorem card_isPSL_three_five {X : Type} [Group X] (h : IsPSL 3 5 1 X) : Nat.card X = 372000 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_three_five h

end CFSG.Quasithin.S146zX

namespace CFSG.Quasithin.Stellmacher.CD.L3YC

public theorem card_psl_two_seven {X : Type} [Group X] (h : IsPSL 2 7 1 X) : Nat.card X = 168 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_two_seven h

end CFSG.Quasithin.Stellmacher.CD.L3YC

namespace CFSG.Quasithin.Stellmacher.CD.L3YC

public theorem card_psl_two_forty_nine {X : Type} [Group X] (h : IsPSL 2 7 2 X) : Nat.card X = 58800 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_two_forty_nine h

end CFSG.Quasithin.Stellmacher.CD.L3YC

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.Open
open CFSG.Quasithin
variable {X : Type} [Group X]

public theorem card_L37 (h : IsPSL 3 7 1 X) : Nat.card X = 1876896 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_three_seven h

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.Quasithin.H13.L34Br

public theorem card_of_isPSL_two {Y : Type} [Group Y] (h : IsPSL 2 2 2 Y) : Nat.card Y = 60 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_two_four h

end CFSG.Quasithin.H13.L34Br
