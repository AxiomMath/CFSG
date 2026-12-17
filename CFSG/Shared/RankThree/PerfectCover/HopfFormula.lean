module

public import CFSG.RankThree.PerfectCover.HopfCover
import CFSG.LieType.Steinberg.CentralExt.MultiplierCongr
import CFSG.RankThree.PerfectCover.HopfFormula

namespace CFSG.OddStandard.ONanRec.B2
open Subgroup
open CFSG.RankThree.PerfectCover
open CFSG.LieType.Steinberg.CentralExt
open scoped commutatorElement

public theorem card_hopfMultiplier_congr {X X' : Type} [Group X] [Group X'] (e : X ≃* X') :
    Nat.card (hopfMultiplier X) = Nat.card (hopfMultiplier X') :=
  Nat.card_congr ((hopfMultiplierEquivGriess X).symm.trans
    ((griessHopfMultiplierCongr e).trans (hopfMultiplierEquivGriess X'))).toEquiv

end CFSG.OddStandard.ONanRec.B2
